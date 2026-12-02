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
def SlotStand.schritt : SlotStand → SlotEreignis → Option (SlotStand × Step)
  | st, .alloc ctx obj dur =>
    match h : st.arena.alloc with
    | .weiter slot a' =>
      let g := st.gen slot
      some ({ st with arena := a', gen := Function.update st.gen slot (g + 1),
        lebend := Function.update st.lebend slot true },
        .alloc ctx obj 1 0 .data 0 dur)
    | .halt _ => none
  | st, .free ctx h obj dur =>
    if h.gueltigIn st then
      some ({ st with lebend := Function.update st.lebend h.slot false },
        .free ctx (h.cap obj) dur)
    else none
  | st, .zugriff ctx h obj ev dur =>
    if h.gueltigIn st ∧ ev.loc = obj then
      some (st, .access ctx (h.cap obj) ev none dur)
    else none

/-- The invisible counter reset after the per-slot frees of a `reset`: the table is empty and
    every slot is dead; generations are untouched, so every pre-reset handle stays stale. -/
def SlotStand.beendeReset (st : SlotStand) : SlotStand :=
  { st with arena := st.arena.reset, lebend := fun _ => false }

/-- Growth extends a closed table; generations and liveness are untouched. -/
def SlotStand.wachse (st : SlotStand) (mehr : Nat) : SlotStand :=
  { st with arena := st.arena.grow mehr }

/-- A slot trace and the `Ref` run it reports. `none` is a refused trace. -/
def SlotStand.lauf : SlotStand → List SlotEreignis → Option (SlotStand × List Step)
  | st, [] => some (st, [])
  | st, e :: rest =>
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
theorem schritt_alloc_slot (st : SlotStand) (ctx obj : Nat) (dur : Nat)
    (st' : SlotStand) (r : Step) (h : st.schritt (.alloc ctx obj dur) = some (st', r)) :
    ∃ (slot : Nat) (a' : Arena), st.arena.alloc = .weiter slot a' ∧ slot = st.arena.belegt := by
  simp only [SlotStand.schritt] at h
  cases hall : st.arena.alloc with
  | halt _ =>
    simp only [hall] at h
    cases h
  | weiter slot a' =>
    simp only [hall] at h
    cases h
    exact ⟨slot, a', hall, rfl⟩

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
      have hslot : slot = st.arena.belegt := by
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
    intro _
    show _ ≤ _ + mehr
    exact Nat.le_add_right _ _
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
  · simp only [SlotStand.schritt, if_neg hstale]
  · simp only [SlotStand.schritt, if_neg (fun hcon => hstale hcon.1)]

/-- The decidable checker over slot traces: walk the slot machine, refuse the first bad step.
    This is the specified decision for stale slot uses (N586), staleness after `reset` (N211)
    and the same rule for a generated `remove`: a use the walk cannot place is refused. -/
def pruefeSlotSpur : SlotStand → List SlotEreignis → Bool
  | _, [] => true
  | st, e :: rest =>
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
    | some p =>
      obtain ⟨st', r⟩ := p
      have htrue : pruefeSlotSpur st' rest = true := by
        simp only [pruefeSlotSpur, hsch] at h
        exact h
      obtain ⟨st'', rs, hlauf⟩ := ih htrue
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
theorem slotAlloc_bildSicher (st : SlotStand) (s : State) (c ctx objC : Ctx) (obj : Nat → Nat)
    (dur : Nat)
    (hinv : SlotInvariante st) (hent : st.entspricht s c obj) (hres : SlotBereichReserviert s obj)
    (hdis : ObjekteDisjunkt obj)
    (slot : Nat) (a' : Arena) (halloc : st.arena.alloc = .weiter slot a')
    (st' : SlotStand) (r : Step) (hsch : st.schritt (.alloc ctx objC dur) = some (st', r)) :
    memorySafeAt s r := by
  obtain ⟨aslot, aa', _, _⟩ := schritt_alloc_slot st ctx objC dur st' r hsch
  subst aslot
  simp only [SlotStand.schritt, hall
...[truncated 20887 chars]