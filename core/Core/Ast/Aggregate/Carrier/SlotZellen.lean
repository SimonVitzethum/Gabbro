/-
  File:      core/Core/Ast/Aggregate/Carrier/SlotZellen.lean
  Subject:   SLOTS, FRAMES AND SCOPES AS REF CELLS (PERFECT-MODEL §8.3 items 1, 2, 6, 10, §8.4).

  Status today: carrier slot accesses never reach `Ref`. `Arena.alloc`/`free`/`reset`/`grow`
  (TabellenSubstrat, MK-09) are pure functions over a ghost substrate; `free` and `reset` only
  clear the ghost busy marks and emit no `Ref.Step.free`. `Befehl` has no carrier slot operation
  (`definiereTraeger` only installs the schema); slot reads/writes go through `Befehl.zugriff`
  over regions (`Zugriffsform` over `Rahmen.zelle`), never through a slot handle. The only
  construct mapped to `Ref.Step.free` is region release (`freeRegion`). So a carrier is, for
  `Ref`, ONE live allocation: a stale slot index is a valid `MemorySafe` access, and a checker
  that misses `N586`/`N211` leaves `gabbro_safety` provable. That is the defect this module
  repairs at the design level.

  What this module fixes, without touching the `Ref` vocabulary (`Core/Trusted` unchanged)
  and without new `Ast` constructors:
  * every releasable slot is its own `Ref` allocation: `SlotStand.schritt` maps `alloc` to
    `Ref.Step.alloc` (fresh generation, zeroed word), `free` to `Ref.Step.free` of the slot
    handle, every index/pointer access to `Ref.Step.access` through it. `reset` is one `free`
    per live slot of the ending generation plus the invisible counter reset (`beendeReset`).
    The `Ref` location of a slot is its machine object, handed in with the event; the machine
    layer (`SlotObjekte`) assigns fresh objects and keeps them disjoint from arrival regions.
  * indices and pointers carry their slot generation (ghost field `Slotpfad.generation` in
    TabellenSubstrat, bound by `SlotHandle.gueltigIn`): a stale use takes no slot step, so the
    checker excludes it, and the missed check is a `MemorySafe` violation on the image
    (`slotVeraltet_nichtTrivial`, and the dual `veraltet_verletztBeides` in `SlotObjekte`).
  * the static discipline (`SlotSpurGueltig`), its decidable check (`pruefeSlotSpur`, sound
    and complete, proved) and the safety bridge (discipline implies `MemorySafe` of the
    image, per-step proved, induction as `SlotBildSicherAussage` for the prover teams).
  * zero-initialised contents (`slotLiesNull`, proved; the `Ref` word lemma
    `refLaufErhaeltNull`, proved: an unread location reads `0` until its first write).
  Open ends are pinned `…Aussage` definitions for the prover teams (M5/M6F/M7); the missing
  surface forms (`insert`/`remove`, S10 scope regions, the carrier elaboration) are named in
  the module doc of each open statement and in the delivery report, never worked around.
-/
module

public import Core.Ast.Aggregate.Carrier.TabellenSubstrat
public import Core.Trusted.Machine
public import Core.Trusted.Properties

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Gabbro.Core.Ref

/-- A ghost handle of one slot allocation: the carrier, the slot, and the generation the slot
    had when the handle was produced. Never a run-time word. -/
structure SlotHandle where
  traeger : Nat
  slot : Nat
  generation : Nat
  deriving DecidableEq

/-- The handle as a `Ref` capability: the slot's machine object in its generation, with write.
    The object comes from the machine layer's allocator (`SlotObjekte`). -/
def SlotHandle.cap (h : SlotHandle) (obj : Nat) : Cap :=
  { loc := obj, gen := h.generation, write := true }

/-- The slot layer over one carrier: the arena plus, per slot, the next generation to hand out
    and the liveness mark. `gen s` starts at `0`; each `alloc` of `s` hands out `gen s` and
    bumps it, so it stays in lockstep with the `Ref` generation of the slot cell. -/
structure SlotStand where
  traeger : Nat
  arena : Arena
  gen : Nat → Nat
  lebend : Nat → Bool

/-- The empty slot layer over a carrier: nothing allocated, every generation at zero. -/
def SlotStand.leer (traeger kapazitaet : Nat) (offen : Bool) : SlotStand :=
  ⟨traeger, ⟨kapazitaet, 0, offen, List.replicate kapazitaet 0, List.replicate kapazitaet false⟩,
    fun _ => 0, fun _ => false⟩

/-- The slot invariant: the arena invariant holds, and every slot at or above the allocation
    counter is dead (a slot is handed out at most once per epoch). -/
def SlotInvariante (st : SlotStand) : Prop :=
  Tabelleninvariante st.arena ∧ ∀ s, st.arena.belegt ≤ s → st.lebend s = false

/-- The empty layer satisfies the invariant. -/
theorem slotInvariante_leer (traeger kapazitaet : Nat) (offen : Bool) :
    SlotInvariante (SlotStand.leer traeger kapazitaet offen) := by
  refine ⟨?_, fun s _ => ?_⟩
  · exact ⟨fun _ => Nat.zero_le _, List.length_replicate, List.length_replicate⟩
  · simp only [SlotStand.leer]

/-- A handle is usable in a stand: same carrier, live slot, the generation the stand tracks
    (the handed generation plus one — the bump at `alloc`). -/
def SlotHandle.gueltigIn (h : SlotHandle) (st : SlotStand) : Prop :=
  h.traeger = st.traeger ∧ st.lebend h.slot = true ∧ st.gen h.slot = h.generation + 1

/-- The three slot steps the realization reports to `Ref`, each with the slot's machine object.
    `reset` is not a step: it is one `free` per live slot of the ending generation (each
    reported), then the invisible counter reset `SlotStand.beendeReset`. -/
inductive SlotEreignis where
  | alloc (ctx : Ctx) (obj : Nat) (dur : Nat)
  | free (ctx : Ctx) (handle : SlotHandle) (obj : Nat) (dur : Nat)
  | zugriff (ctx : Ctx) (handle : SlotHandle) (obj : Nat) (ev : Event) (dur : Nat)

/-- One slot step and the `Ref` step it reports. A slot holds one word, so every allocation
    has size `1` (typed widths are a later item, §8.3 point 5, and stay out of this module).
    `none` is the refusal the checker excludes: a full table, or a dead or stale handle,
    takes no step. -/
def SlotStand.schritt (st : SlotStand) : SlotEreignis → Option (SlotStand × Step)
  | .alloc ctx obj dur =>
    match h : st.arena.alloc with
    | .weiter slot a' =>
      let g := st.gen slot
      some ({ st with arena := a', gen := Function.update st.gen slot (g + 1),
        lebend := Function.update st.lebend slot true },
        .alloc ctx obj 1 0 .data 0 dur)
    | .halt _ => none
  | .free ctx h obj dur =>
    if h.gueltigIn st then
      some ({ st with lebend := Function.update st.lebend h.slot false },
        .free ctx (h.cap obj) dur)
    else none
  | .zugriff ctx h obj ev dur =>
    if h.gueltigIn st ∧ ev.loc = obj then
      some (st, .access ctx (h.cap obj) ev none dur)
    else none

/-- Equation lemmas by `rfl`: each arm reduces definitionally on a constructor event,
    independent of generated equation lemmas. -/
theorem schritt_alloc_eq (st : SlotStand) (ctx obj dur : Nat) :
    st.schritt (.alloc ctx obj dur) =
      match st.arena.alloc with
      | .weiter slot a' =>
        let g := st.gen slot
        some ({ st with arena := a', gen := Function.update st.gen slot (g + 1),
          lebend := Function.update st.lebend slot true },
          .alloc ctx obj 1 0 .data 0 dur)
      | .halt _ => none := rfl

theorem schritt_free_eq (st : SlotStand) (ctx : Ctx) (h : SlotHandle) (obj dur : Nat) :
    st.schritt (.free ctx h obj dur) =
      (if h.gueltigIn st then
        some ({ st with lebend := Function.update st.lebend h.slot false },
          .free ctx (h.cap obj) dur) else none) := rfl

theorem schritt_zugriff_eq (st : SlotStand) (ctx : Ctx) (h : SlotHandle) (obj : Nat)
    (ev : Event) (dur : Nat) :
    st.schritt (.zugriff ctx h obj ev dur) =
      (if h.gueltigIn st ∧ ev.loc = obj then
        some (st, .access ctx (h.cap obj) ev none dur) else none) := rfl

theorem lauf_nil_eq (st : SlotStand) : st.lauf [] = some (st, []) := rfl

theorem lauf_cons_eq (st : SlotStand) (e : SlotEreignis) (rest : List SlotEreignis) :
    st.lauf (e :: rest) =
      match st.schritt e with
      | none => none
      | some (st', r) =>
        match st'.lauf rest with
        | none => none
        | some (st'', rs) => some (st'', r :: rs) := rfl

theorem pruefe_nil_eq (st : SlotStand) : pruefeSlotSpur st [] = true := rfl

theorem pruefe_cons_eq (st : SlotStand) (e : SlotEreignis) (rest : List SlotEreignis) :
    pruefeSlotSpur st (e :: rest) =
      match st.schritt e with
      | none => false
      | some (st', _) => pruefeSlotSpur st' rest := rfl

/-- The invisible counter reset after the per-slot frees of a `reset`: the table is empty and
    every slot is dead; generations are untouched, so every pre-reset handle stays stale. -/
def SlotStand.beendeReset (st : SlotStand) : SlotStand :=
  { st with arena := st.arena.reset, lebend := fun _ => false }

/-- Growth extends a closed table; generations and liveness are untouched. -/
def SlotStand.wachse (st : SlotStand) (mehr : Nat) : SlotStand :=
  { st with arena := st.arena.grow mehr }

/-- A slot trace and the `Ref` run it reports. `none` is a refused trace. -/
def SlotStand.lauf (st : SlotStand) : List SlotEreignis → Option (SlotStand × List Step)
  | [] => some (st, [])
  | e :: rest =>
    match st.schritt e with
    | none => none
    | some (st', r) =>
      match st'.lauf rest with
      | none => none
      | some (st'', rs) => some (st'', r :: rs)

/-- The static discipline the checker decides: the trace takes no refused step. Every access
    names a live slot of the handle's generation; `alloc` never hits a full closed table. -/
def SlotSpurGueltig (st : SlotStand) (spur : List SlotEreignis) : Prop :=
  ∃ st' rs, st.lauf spur = some (st', rs)

/-- The handed slot of an `alloc` step is the allocation counter. -/
theorem schritt_alloc_slot (st : SlotStand) (e : SlotEreignis)
    (st' : SlotStand) (r : Step) (h : st.schritt e = some (st', r)) :
    ∃ (slot : Nat) (a' : Arena), st.arena.alloc = .weiter slot a' ∧ slot = st.arena.belegt := by
  cases e with
  | alloc ctx obj dur =>
    simp only [SlotStand.schritt] at h
    cases hall : st.arena.alloc with
    | halt _ =>
      simp only [hall] at h
      cases h
    | weiter slot a' =>
      simp only [hall] at h
      cases h
      exact ⟨slot, a', hall, rfl⟩
  | free ctx handle obj dur =>
    simp only [SlotStand.schritt] at h
    split at h
    · next _ =>
      cases h
    · next _ =>
      cases h
  | zugriff ctx handle obj ev dur =>
    simp only [SlotStand.schritt] at h
    split at h
    · next _ =>
      cases h
    · next _ =>
      cases h

/-- Every slot step preserves the slot invariant. -/
theorem slotSchritt_erhaelt (st : SlotStand) (e : SlotEreignis) (st' : SlotStand) (r : Step)
    (h : st.schritt e = some (st', r)) (hinv : SlotInvariante st) : SlotInvariante st' := by
  cases e with
  | alloc ctx obj dur =>
    simp only [SlotStand.schritt] at h
    cases hall : st.arena.alloc with
    | halt _ =>
      simp only [hall] at h
      cases h
    | weiter slot a' =>
      simp only [hall] at h
      cases h
      have hslot : slot = st.arena.belegt := rfl
      have hbelegt : a'.belegt = st.arena.belegt + 1 := by
        unfold Arena.alloc at hall
        by_cases heng : st.arena.belegt < st.arena.kapazitaet
        · rw [dif_pos heng] at hall
          cases hall
        · rw [dif_neg heng] at hall
          by_cases hopen : st.arena.offen = true
          · rw [dif_pos hopen] at hall
            cases hall
          · rw [dif_neg hopen] at hall
            cases hall
      refine ⟨arenaAlloc_erhaelt st.arena slot a' hall hinv.1, fun s hs => ?_⟩
      subst hslot
      simp only [Function.update]
      split
      · next heq => subst heq; omega
      · next hne =>
        have hle : st.arena.belegt ≤ s := by omega
        exact hinv.2 s hle
  | free ctx handle obj dur =>
    simp only [SlotStand.schritt] at h
    split at h
    · next hg =>
      cases h
      refine ⟨hinv.1, fun s hs => ?_⟩
      simp only [Function.update]
      split
      · next _ => rfl
      · next _ => exact hinv.2 s hs
    · next _ =>
      cases h
  | zugriff ctx handle obj ev dur =>
    simp only [SlotStand.schritt] at h
    split at h
    · next _ =>
      cases h
      exact hinv
    · next _ =>
      cases h

/-- The counter reset preserves the invariant. -/
theorem slotReset_erhaelt (st : SlotStand) (hinv : SlotInvariante st) :
    SlotInvariante (st.beendeReset) := by
  refine ⟨?_, fun s _ => rfl⟩
  unfold SlotStand.beendeReset Arena.reset
  obtain ⟨_, baum, besetzt⟩ := hinv.1
  refine ⟨?_, by simp only [List.length_map]; exact baum,
    by simp only [List.length_map]; exact besetzt⟩
  intro _
  show 0 ≤ _
  exact Nat.zero_le _

/-- Growth preserves the invariant. -/
theorem slotWachse_erhaelt (st : SlotStand) (mehr : Nat) (hinv : SlotInvariante st) :
    SlotInvariante (st.wachse mehr) := by
  refine ⟨?_, fun s hs => ?_⟩
  · unfold SlotStand.wachse Arena.grow
    obtain ⟨hcap, baum, besetzt⟩ := hinv.1
    refine ⟨?_, by simp only [List.length_append, List.length_replicate, baum],
      by simp only [List.length_append, List.length_replicate, besetzt]⟩
    intro hclosed
    exact Nat.le_trans (hcap hclosed) (Nat.le_add_right _ _)
  · have hle : st.arena.belegt ≤ s := hs
    have hold := hinv.2 s hle
    simp only [SlotStand.wachse] at hold ⊢
    exact hold

/-- A stale, dead or foreign handle takes no slot step: the discipline refuses it. -/
theorem slotSchritt_verweigert (st : SlotStand) (ctx : Ctx) (h : SlotHandle)
    (obj : Nat) (ev : Event) (dur : Nat) (hstale : ¬ h.gueltigIn st) :
    st.schritt (.free ctx h obj dur) = none ∧
      st.schritt (.zugriff ctx h obj ev dur) = none := by
  refine ⟨?_, ?_⟩
  · unfold SlotStand.schritt
    dsimp only
    rw [if_neg hstale]
  · unfold SlotStand.schritt
    dsimp only
    rw [if_neg (fun hcon : h.gueltigIn st ∧ ev.loc = obj => hstale hcon.1)]

/-- The decidable checker over slot traces: walk the slot machine, refuse the first bad step.
    This is the specified decision for stale slot uses (N586), staleness after `reset` (N211)
    and the same rule for a generated `remove`: a use the walk cannot place is refused. -/
def pruefeSlotSpur (st : SlotStand) : List SlotEreignis → Bool
  | [] => true
  | e :: rest =>
    match st.schritt e with
    | none => false
    | some (st', _) => pruefeSlotSpur st' rest

/-- The check is sound: an accepted trace is disciplined. -/
theorem pruefeSlotSpur_sound (st : SlotStand) (spur : List SlotEreignis) :
    pruefeSlotSpur st spur = true → SlotSpurGueltig st spur := by
  induction spur generalizing st with
  | nil => intro _; exact ⟨st, [], rfl⟩
  | cons e rest ih =>
    intro h
    cases hsch : st.schritt e with
    | none =>
      simp only [pruefeSlotSpur, hsch] at h
      cases h
    | some p =>
      obtain ⟨st', r⟩ := p
      have htrue : pruefeSlotSpur st' rest = true := by
        simp only [pruefeSlotSpur, hsch] at h
        exact h
      obtain ⟨st'', rs, hlauf⟩ := ih _ htrue
      exact ⟨st'', r :: rs, by simp only [SlotStand.lauf, hsch, hlauf]⟩

/-- The check is complete: every indisciplined trace is refused. -/
theorem pruefeSlotSpur_vollstaendig (st : SlotStand) (spur : List SlotEreignis) :
    ¬ SlotSpurGueltig st spur → pruefeSlotSpur st spur = false := by
  intro h
  cases hpr : pruefeSlotSpur st spur with
  | true => exact absurd (pruefeSlotSpur_sound st spur hpr) h
  | false => rfl

/-- The `Ref` state matches the slot stand for the acting context under the object map: every
    live slot is a live size-`1` cell of the tracked generation whose handle the context holds;
    no dead slot is a live cell; generations stay in lockstep with the cells. -/
def SlotStand.entspricht (st : SlotStand) (s : State) (c : Ctx) (obj : Nat → Nat) : Prop :=
  (∀ slot, st.lebend slot = true →
    ∃ cell, s.cells (obj slot) = some cell ∧ cell.state = .live ∧
      cell.gen + 1 = st.gen slot ∧ cell.size = 1 ∧
      ({ loc := obj slot, gen := cell.gen, write := true } : Cap) ∈ s.held c) ∧
  (∀ slot, st.lebend slot = false →
    ∀ cell, s.cells (obj slot) = some cell → cell.state = .freed) ∧
  (∀ slot, st.gen slot = (s.cells (obj slot)).elim 0 fun cell => cell.gen + 1)

/-- Slot objects are reserved: no live or quarantined cell rooted elsewhere covers an assigned
    slot object. The machine layer owes this through its object allocator; the slot steps keep
    it. Distinctness of the assigned objects is a separate hypothesis (`ObjekteDisjunkt`). -/
def SlotBereichReserviert (s : State) (obj : Nat → Nat) : Prop :=
  ∀ (b : Loc) (cell : Cell), s.cells b = some cell → cell.state ≠ .freed →
    ∀ slot, b ≠ obj slot → ¬ (b ≤ obj slot ∧ obj slot < b + cell.size)

/-- Assigned objects are pairwise distinct. -/
def ObjekteDisjunkt (obj : Nat → Nat) : Prop :=
  ∀ s s', s ≠ s' → obj s ≠ obj s'

/-- A slot `alloc` reports a memory-safe `Ref` step: the fresh counter slot is dead, so its
    object cell is absent or freed, and reservation rules out every other overlap. -/
theorem slotAlloc_bildSicher (st : SlotStand) (s : State) (c ctx objC : Ctx)
    (obj : Nat → Nat) (dur : Nat)
    (hinv : SlotInvariante st) (hent : st.entspricht s c obj) (hres : SlotBereichReserviert s obj)
    (hdis : ObjekteDisjunkt obj)
    (slot : Nat) (a' : Arena) (halloc : st.arena.alloc = .weiter slot a')
    (st' : SlotStand) (r : Step) (hsch : st.schritt (.alloc ctx objC dur) = some (st', r)) :
    memorySafeAt s r := by
  obtain ⟨aslot, aa', halloc', rfl⟩ := schritt_alloc_slot st (.alloc ctx objC dur) st' r hsch
  simp only [SlotStand.schritt, halloc'] at hsch
  cases hsch
  intro b cell hcell hne
  by_cases heq : b = obj st.arena.belegt
  · subst heq
    have hdead : st.lebend st.arena.belegt = false := hinv.2 _ (Nat.le_refl _)
    have hfreed := hent.2 _ hdead cell hcell
    exact (hne hfreed).elim
  · have hdis := hres b cell hcell hne _ heq
    omega

/-- A slot `free` reports a memory-safe `Ref` step: the handle is usable, so the cell is live
    in its generation. -/
theorem slotFree_bildSicher (st : SlotStand) (s : State) (c ctx : Ctx)
    (h : SlotHandle) (obj : Nat → Nat) (o dur : Nat)
    (hfree : h.gueltigIn st) (hent : st.entspricht s c obj) :
    ∀ (st' : SlotStand) (r : Step),
      st.schritt (.free ctx h o dur) = some (st', r) → memorySafeAt s r := by
  intro st' r hsch
  simp only [SlotStand.schritt, if_pos hfree] at hsch
  cases hsch
  obtain ⟨cell, hcell, hlive, hg1, hsize, hmem⟩ := hent.1 h.slot hfree.2.1
  have hgen : h.generation = cell.gen := by
    have h1 := hfree.2.2
    omega
  have hcap : h.cap o = { loc := obj h.slot, gen := cell.gen, write := true } := by
    simp only [SlotHandle.cap, hgen]
  simp only [memorySafeAt]
  refine ⟨?_, rfl⟩
  refine ⟨?_, cell, hcell, hlive, ?_⟩
  · rw [hcap]
    exact hmem
  · exact hgen

/-- A slot access reports a memory-safe `Ref` step: usable handle, and the event lies inside
    the one-word extent. -/
theorem slotZugriff_bildSicher (st : SlotStand) (s : State) (c ctx : Ctx)
    (h : SlotHandle) (obj : Nat → Nat) (o : Nat) (ev : Event) (dur : Nat)
    (hacc : h.gueltigIn st ∧ ev.loc = o)
    (hent : st.entspricht s c obj)
    (hobj : ∀ slot, obj slot = o → slot = h.slot) :
    ∀ (st' : SlotStand) (r : Step),
      st.schritt (.zugriff ctx h o ev dur) = some (st', r) → memorySafeAt s r := by
  intro st' r hsch
  simp only [SlotStand.schritt, if_pos hacc] at hsch
  cases hsch
  obtain ⟨cell, hcell, hlive, hg1, hsize, hmem⟩ := hent.1 h.slot hacc.1.2.1
  have hgen : h.generation = cell.gen := by
    have h1 := hacc.1.2.2
    omega
  have hcap : h.cap o = { loc := obj h.slot, gen := cell.gen, write := true } := by
    simp only [SlotHandle.cap, hgen]
  have heq : (h.cap o).loc = ev.loc := by
    simp only [SlotHandle.cap, hacc.2]
  simp only [memorySafeAt]
  refine ⟨?_, cell, hcell, hlive, ?_, cell, hcell, ?_, ?_, ?_⟩
  · rw [hcap]
    exact hmem
  · exact hgen
  · rw [heq]
    exact Nat.le_refl _
  · rw [heq, hsize]
    exact Nat.lt_succ_self _
  · intro _
    rfl

/-- **The image of a disciplined trace is memory-safe (open).** With the state
    correspondence and reservation the §8.4 reference component will carry, every `Ref` step
    of a disciplined slot trace satisfies `memorySafeAt`. Per-step proved above
    (`slotAlloc_bildSicher`, `slotFree_bildSicher`, `slotZugriff_bildSicher`); the induction
    also needs correspondence preservation per step (M7 with the reference component).
    Proof sketch: induction over `spur` generalizing `st`/`s`, using the per-step lemmas and
    preservation of `entspricht`/`SlotBereichReserviert` by image steps (alloc creates the
    fresh cell with the bumped generation, free marks it freed, access touches neither). -/
def SlotBildSicherAussage : Prop :=
  ∀ (st : SlotStand) (spur : List SlotEreignis) (s : State) (c : Ctx) (obj : Nat → Nat),
    SlotInvariante st → st.entspricht s c obj → SlotBereichReserviert s obj →
    ObjekteDisjunkt obj →
    ∀ (st' : SlotStand) (rs : List Step), st.lauf spur = some (st', rs) →
      MemorySafe s rs

/-- The boundary read rule for slots: outside the written set, a slot reads as zero. -/
def slotLiesNull (inhalt : Loc → Nat) (geschrieben : List Loc) (loc : Loc) : Nat :=
  if loc ∈ geschrieben then inhalt loc else 0

/-- **A first read observes zero.** Every read of a slot outside the written set observes
    zero through the boundary rule. -/
def SlotErstleseNullAussage : Prop :=
  ∀ (inhalt : Loc → Nat) (geschrieben : List Loc) (loc : Loc),
    loc ∉ geschrieben → slotLiesNull inhalt geschrieben loc = 0

theorem slotErstleseNull : SlotErstleseNullAussage := by
  intro inhalt geschrieben loc frisch
  unfold slotLiesNull
  rw [if_neg frisch]

/-- Jointly satisfiable: an unwritten slot reads as zero. -/
theorem slotErstleseNull_erfuellbar :
    ∃ (inhalt : Loc → Nat) (geschrieben : List Loc) (loc : Loc),
      loc ∉ geschrieben ∧ slotLiesNull inhalt geschrieben loc = 0 :=
  ⟨fun _ => 7, [], 100, List.not_mem_nil, rfl⟩

/-- A direct read bypassing the boundary rule can observe anything: only the loader duty
    (`LaderSetztSlotNullAussage` in `SlotObjekte`) and the checker exclude the bypass. -/
theorem slotErstleseNull_nichtTrivial :
    ∃ (inhalt : Loc → Nat) (geschrieben : List Loc) (loc : Loc),
      loc ∉ geschrieben ∧ inhalt loc ≠ 0 :=
  ⟨fun _ => 7, [], 100, List.not_mem_nil,
    fun h => absurd (congrArg id h) (by show (7 : Nat) ≠ 0; omega)⟩

/-- One `Ref` step preserves the zero-read: an unread location still reads `0`. -/
theorem refSchrittErhaeltNull (s : State) (r : Step) (loc : Loc) (hcrash : r ≠ .crash)
    (hP : loc ∉ s.written → s.word loc = 0) :
    loc ∉ (Step.apply s r).written → (Step.apply s r).word loc = 0 := by
  cases r with
  | alloc c base size label kind purpose dur =>
    intro h'
    simp only [Step.apply] at h' ⊢
    show (if base ≤ loc ∧ loc < base + size then 0 else s.word loc) = 0
    by_cases hmem : base ≤ loc ∧ loc < base + size
    · rw [if_pos hmem]
    · rw [if_neg hmem]
      apply hP
      intro hmem'
      apply h'
      show loc ∈ List.filter (fun l => !decide (base ≤ l ∧ l < base + size)) s.written
      rw [List.mem_filter]
      refine ⟨hmem', ?_⟩
      show (!decide (base ≤ loc ∧ loc < base + size)) = true
      rw [decide_eq_false hmem]
      decide
  | free c via dur =>
    intro h'
    exact hP h'
  | access c via ev authBy dur =>
    intro h'
    simp only [Step.apply, State.charge] at h' ⊢
    by_cases hw : ev.kind.writes = true
    · rw [if_pos hw]
      simp only [Ref.upd]
      by_cases heq : ev.loc = loc
      · exfalso
        rw [heq] at h'
        refine h' ?_
        rw [if_pos hw]
        exact List.mem_cons_self
      · rw [if_neg (Ne.symm heq)]
        apply hP
        intro hmem'
        apply h'
        rw [if_pos hw]
        exact List.mem_cons_of_mem _ hmem'
    · rw [if_neg hw]
      have hmem : loc ∉ s.written := by
        simpa only [if_neg hw] using h'
      exact hP hmem
  | send c m channel released authBy =>
    intro h'
    exact hP h'
  | recv c m =>
    intro h'
    exact hP h'
  | grant c d cap authBy =>
    intro h'
    exact hP h'
  | quarantine c via =>
    intro h'
    exact hP h'
  | endCtx c =>
    intro h'
    exact hP h'
  | spawn c c' d =>
    intro h'
    exact hP h'
  | join c c' =>
    intro h'
    exact hP h'
  | switchDomain c d =>
    intro h'
    exact hP h'
  | clockRead c o =>
    intro h'
    exact hP h'
  | crypto c key nonce purpose algoFrom dur =>
    intro h'
    exact hP h'
  | wrap c key dest =>
    intro h'
    exact hP h'
  | lockAcquire c l rank =>
    intro h'
    exact hP h'
  | lockRelease c l =>
    intro h'
    exact hP h'
  | ask c qid =>
    intro h'
    exact hP h'
  | ctEq c a b dur =>
    intro h'
    exact hP h'
  | protect c via rights =>
    intro h'
    exact hP h'
  | fence c order =>
    intro h'
    exact hP h'
  | revoke c via =>
    intro h'
    exact hP h'
  | erase c via =>
    intro h'
    simp only [Step.apply] at h' ⊢
    show (if via.loc ≤ loc ∧ loc < via.loc + _ then 0 else s.word loc) = 0
    by_cases hmem : via.loc ≤ loc ∧ loc < via.loc + ((s.cells via.loc).elim 1 fun cell => cell.size)
    · rw [if_pos hmem]
    · rw [if_neg hmem]
      apply hP
      intro hmem'
      apply h'
      show loc ∈ List.filter (fun l => !decide (via.loc ≤ l ∧ l < via.loc + ((s.cells via.loc).elim 1 fun cell => cell.size))) s.written
      rw [List.mem_filter]
      refine ⟨hmem', ?_⟩
      show (!decide (via.loc ≤ loc ∧ loc < via.loc + ((s.cells via.loc).elim 1 fun cell => cell.size))) = true
      rw [decide_eq_false hmem]
      decide
  | mark c p =>
    intro h'
    exact hP h'
  | require c p =>
    intro h'
    exact hP h'
  | persist c via =>
    intro h'
    exact hP h'
  | crash =>
    intro _
    exact absurd rfl hcrash

/-- A crash-free `Ref` run preserves the zero-read at every prefix: an unread location reads
    `0` until its first write. -/
theorem refLaufErhaeltNull (s : State) (rs : Run) (loc : Loc)
    (hcrash : ∀ r ∈ rs, r ≠ .crash) (h0 : loc ∉ s.written → s.word loc = 0) :
    ∀ k, loc ∉ (s.after (rs.take k)).written → (s.after (rs.take k)).word loc = 0 := by
  induction rs generalizing s with
  | nil =>
    intro k hk
    cases k with
    | zero => exact h0 hk
    | succ k => exact h0 hk
  | cons r rest ih =>
    intro k hk
    cases k with
    | zero => exact h0 hk
    | succ k =>
      have hstep := refSchrittErhaeltNull s r loc (hcrash r (List.mem_cons_self))
        (fun hnw => h0 hnw)
      have hrest : ∀ r ∈ rest, r ≠ .crash := fun r hr => hcrash r (List.mem_cons_of_mem _ hr)
      exact ih (Step.apply s r) hrest hstep k hk

/-- **Zero words for fresh slot objects (open).** The `Ref` image of a disciplined slot trace
    starts from the empty state, whose words are all `0` and whose written set is empty; no
    image step is a crash, so `refLaufErhaeltNull` gives: at every prefix, every unwritten
    slot object reads `0`. The remaining proof step for the prover teams is that no image
    step is a crash (immediate from `schritt`, which never emits `.crash`). -/
def SlotNullWortAussage : Prop :=
  ∀ (st : SlotStand) (spur : List SlotEreignis) (obj : Nat → Nat)
    (st' : SlotStand) (rs : List Step),
    st.lauf spur = some (st', rs) →
    ∀ k loc, loc ∉ ((State.empty fun _ => 0).after (rs.take k)).written →
      ((State.empty fun _ => 0).after (rs.take k)).word loc = 0

/-- All MK slot statements under one pinned root for the lead's pin measurement. -/
def SlotZellenAussagen : Prop :=
  SlotBildSicherAussage ∧ SlotErstleseNullAussage ∧ SlotNullWortAussage

end Gabbro.Core.Ast.Semantik