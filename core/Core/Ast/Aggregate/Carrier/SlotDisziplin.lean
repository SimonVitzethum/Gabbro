/-
  File:      core/Core/Ast/Aggregate/Carrier/SlotDisziplin.lean
  Subject:   SLOTS AS REF CELLS II: DISCIPLINE, CHECK AND BRIDGE (PERFECT-MODEL §8.3 items 1, 2, 10).

  The static discipline (`SlotSpurGueltig`), its decidable check (`pruefeSlotSpur`, sound
  and complete) and the safety bridge (discipline implies `MemorySafe` of the `Ref` image;
  per-step lemmas here, the induction `slotBildSicher` in `SlotBild`). Builds on
  `SlotZellen`.
-/
module

public import Core.Ast.Aggregate.Carrier.SlotZellen

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Gabbro.Core.Ref

/-- The decidable checker over slot traces: walk the slot machine, refuse the first bad step.
    This is the specified decision for stale slot uses (N586), staleness after `reset` (N211)
    and the same rule for a generated `remove`: a use the walk cannot place is refused.
    An access whose shape is not the slot word's is refused with the step (§8.3 item 5). -/
def pruefeSlotSpur (st : SlotStand) : List SlotEreignis → Bool
  | [] => true
  | e :: rest =>
    match st.schritt e with
    | none => false
    | some (st', _) => pruefeSlotSpur st' rest

theorem pruefe_nil_eq (st : SlotStand) : pruefeSlotSpur st [] = true := rfl

theorem pruefe_cons_eq (st : SlotStand) (e : SlotEreignis) (rest : List SlotEreignis) :
    pruefeSlotSpur st (e :: rest) =
      match st.schritt e with
      | none => false
      | some (st', _) => pruefeSlotSpur st' rest := rfl

/-- The check is sound: an accepted trace is disciplined. -/
theorem pruefeSlotSpur_sound (st : SlotStand) (spur : List SlotEreignis) :
    pruefeSlotSpur st spur = true → SlotSpurGueltig st spur := by
  induction spur generalizing st with
  | nil => intro _; exact ⟨st, [], rfl⟩
  | cons e rest ih =>
    intro h
    cases hsch : st.schritt e with
    | none =>
      simp only [pruefe_cons_eq, hsch] at h
      cases h
    | some p =>
      obtain ⟨st', r⟩ := p
      have htrue : pruefeSlotSpur st' rest = true := by
        simp only [pruefe_cons_eq, hsch] at h
        exact h
      obtain ⟨st'', rs, hlauf⟩ := ih _ htrue
      exact ⟨st'', r :: rs, by simp only [lauf_cons_eq, hsch, hlauf]⟩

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

/-- Assigned live cells carry the slot word layout and are not executable. The open induction
    establishes this alongside `entspricht`; the bridge needs it for the layout and `exec`
    conjuncts of `memorySafeAt`. -/
def SlotLayoutEingehalten (st : SlotStand) (s : State) (obj : Nat → Nat) : Prop :=
  ∀ slot, st.lebend slot = true → ∀ cell, s.cells (obj slot) = some cell →
    cell.layout = SlotWortLayout ∧ cell.exec = false

/-- A slot `alloc` reports a memory-safe `Ref` step: the fresh counter slot is dead, so its
    object cell is absent or freed, and reservation rules out every other overlap. -/
theorem slotAlloc_bildSicher (st : SlotStand) (s : State) (c objC : Ctx)
    (obj : Nat → Nat) (dur : Nat)
    (hinv : SlotInvariante st) (hent : st.entspricht s c obj) (hres : SlotBereichReserviert s obj)
    (hdis : ObjekteDisjunkt obj)
    (hobjC : objC = obj st.arena.belegt)
    (st' : SlotStand) (r : Step) (hsch : st.schritt (.alloc c objC dur) = some (st', r)) :
    memorySafeAt s r := by
  obtain ⟨aslot, aa', halloc', rfl⟩ := schritt_alloc_slot st c objC dur st' r hsch
  subst hobjC
  simp only [schritt_alloc_eq, halloc'] at hsch
  cases hsch
  refine ⟨?_, ?_⟩
  · intro b cell hcell hne
    by_cases heq : b = obj st.arena.belegt
    · subst heq
      have hdead : st.lebend st.arena.belegt = false := hinv.2 _ (Nat.le_refl _)
      have hfreed := hent.2.1 _ hdead cell hcell
      exact (hne hfreed).elim
    · have hdis := hres b cell hcell hne _ heq
      by_cases hle : b + cell.size ≤ obj st.arena.belegt
      · exact Or.inl hle
      · have h1 : obj st.arena.belegt < b + cell.size := lt_of_not_ge hle
        have hXb : obj st.arena.belegt < b := by
          by_contra hcon
          exact hdis ⟨not_lt.mp hcon, h1⟩
        omega
  · intro off ty w hlay
    have hlay' : (if off = (0 : Nat) then (some (0, 1) : Option (Nat × Nat)) else none) = some (ty, w) := hlay
    split at hlay'
    · next heq =>
      cases hlay'
      subst heq
      omega
    · next _ =>
      cases hlay'

/-- A slot `free` reports a memory-safe `Ref` step: the handle is usable, so the cell is live
    in its generation. -/
theorem slotFree_bildSicher (st : SlotStand) (s : State) (c : Ctx)
    (h : SlotHandle) (obj : Nat → Nat) (o dur : Nat)
    (hfree : h.gueltigIn st) (hent : st.entspricht s c obj)
    (hobjEq : o = obj h.slot) :
    ∀ (st' : SlotStand) (r : Step),
      st.schritt (.free c h o dur) = some (st', r) → memorySafeAt s r := by
  intro st' r hsch
  simp only [schritt_free_eq, if_pos hfree] at hsch
  cases hsch
  have hg := (gueltigIn_iff h st).mp hfree
  obtain ⟨cell, hcell, hlive, hg1, hsize, hmem⟩ := hent.1 h.slot hg.2.1
  have hgen : h.generation = cell.gen := by
    have h1 := hg.2.2
    omega
  have hcap : h.cap o = { loc := o, gen := cell.gen, write := true } := by
    simp only [SlotHandle.cap, hgen]
  rw [←hobjEq] at hcell
  have hmem' : h.cap o ∈ s.held c := by
    rw [hcap, hobjEq]
    exact hmem
  have hgen' : (h.cap o).gen = cell.gen := hgen
  exact ⟨⟨hmem', cell, hcell, hlive, hgen'⟩, rfl⟩

/-- A slot access reports a memory-safe `Ref` step: the step succeeds, so the handle is
    usable and the event lies inside the one-word extent with the slot word's shape (read
    off the successful step by `schritt_zugriff_bedingung`); the layout match then follows
    from `SlotLayoutEingehalten`. No premise over all events. -/
theorem slotZugriff_bildSicher (st : SlotStand) (s : State) (c : Ctx)
    (h : SlotHandle) (obj : Nat → Nat) (o : Nat) (ev : Event) (dur : Nat)
    (hent : st.entspricht s c obj)
    (hobj : ∀ slot, obj slot = o → slot = h.slot)
    (hobjEq : o = obj h.slot)
    (hlay : SlotLayoutEingehalten st s obj) :
    ∀ (st' : SlotStand) (r : Step),
      st.schritt (.zugriff c h o ev dur) = some (st', r) → memorySafeAt s r := by
  intro st' r hsch
  have hcon := schritt_zugriff_bedingung st c h o ev dur st' r hsch
  simp only [schritt_zugriff_eq, if_pos hcon] at hsch
  cases hsch
  have hg := (gueltigIn_iff h st).mp hcon.1
  obtain ⟨cell, hcell, hlive, hg1, hsize, hmem⟩ := hent.1 h.slot hg.2.1
  have hlaypair : cell.layout = SlotWortLayout ∧ cell.exec = false :=
    hlay h.slot hg.2.1 cell hcell
  have hgen : h.generation = cell.gen := by
    have h1 := hg.2.2
    omega
  have hcap : h.cap o = { loc := o, gen := cell.gen, write := true } := by
    simp only [SlotHandle.cap, hgen]
  rw [←hobjEq] at hcell
  have heq : (h.cap o).loc = ev.loc := by
    simp only [SlotHandle.cap, hcon.2.1]
  have hmem' : h.cap o ∈ s.held c := by
    rw [hcap, hobjEq]
    exact hmem
  have hle' : (h.cap o).loc ≤ ev.loc := by
    rw [heq]
  have hlt' : ev.loc < (h.cap o).loc + cell.size := by
    rw [heq, hsize]
    exact Nat.lt_succ_self _
  have himp' : ev.kind.writes = true → (h.cap o).write = true := fun _ => rfl
  have hgen' : (h.cap o).gen = cell.gen := hgen
  have hlayMatch : cell.layout (ev.loc - (h.cap o).loc) = some (ev.ty, ev.width) := by
    have hsub : ev.loc - (h.cap o).loc = 0 := by
      rw [heq]
      exact Nat.sub_self _
    have hlay0 : SlotWortLayout 0 = some (0, 1) := rfl
    rw [hlaypair.1, hsub, hcon.2.2.1, hcon.2.2.2, hlay0]
  have hexecOff : ev.kind.writes = true → cell.exec = false := fun _ => hlaypair.2
  exact ⟨⟨hmem', cell, hcell, hlive, hgen'⟩, cell, hcell, hle', hlt', himp', hlayMatch, hexecOff⟩

/-- Memory safety composes over cons: the head is safe now, the tail after its step. -/
theorem memorySafe_cons (s : State) (r : Step) (rs : List Step) :
    memorySafeAt s r → MemorySafe (Step.apply s r) rs → MemorySafe s (r :: rs) := by
  intro h1 h2 k st hk
  cases k with
  | zero =>
    simp only [List.getElem?_cons_zero] at hk
    cases hk
    exact h1
  | succ k =>
    simp only [List.getElem?_cons_succ] at hk
    have htake : (r :: rs).take (k + 1) = r :: rs.take k := List.take_succ_cons
    rw [htake]
    have hafter : State.after s (r :: rs.take k) =
        State.after (Step.apply s r) (rs.take k) := rfl
    rw [hafter]
    exact h2 k st hk

/-- The cell an `alloc` image step creates: size one, the bumped generation, live, carrying
    the slot word layout and held with write. -/
def slotAllocZelle (s : State) (c : Ctx) (objC : Nat) : Cell :=
  { size := 1, owner := s.dom c, gen := (s.cells objC).elim 0 fun cell => cell.gen + 1,
    label := 0, kind := .data, purpose := 0, state := .live, layout := SlotWortLayout,
    exec := false }

/-- The capability an `alloc` image step hands out. -/
def slotAllocCap (s : State) (objC : Nat) : Cap :=
  { loc := objC, gen := (s.cells objC).elim 0 fun cell => cell.gen + 1, write := true }

/-- The trace is placed on the object map under one context: every event runs under `c`,
    every `alloc` names the map's object for the allocation counter, every `free` and
    `zugriff` the map's object for its slot. The stand alone cannot place objects — the
    Vorgang layer resolves them through its allocator (`SlotVorgang.schritt`), so the
    agreement is a premise here and a lemma there. Without it the statement would be
    false: a trace naming any other object takes its steps, but the image capability is
    not held; and the correspondence below speaks about the acting context, so a step of
    another context needs its own. Single-context slot sessions are the proved case;
    sharing a slot across contexts is future work with the Vorgang bridge. -/
def SpurStimmtMitObj (st : SlotStand) (c : Ctx) : List SlotEreignis → (Nat → Nat) → Prop
  | [], _ => True
  | .alloc ec objC dur :: rest, obj =>
    ec = c ∧ objC = obj st.arena.belegt ∧
    ∀ st' r, st.schritt (.alloc ec objC dur) = some (st', r) →
      SpurStimmtMitObj st' c rest obj
  | .free ec h o dur :: rest, obj =>
    ec = c ∧ o = obj h.slot ∧
    ∀ st' r, st.schritt (.free ec h o dur) = some (st', r) →
      SpurStimmtMitObj st' c rest obj
  | .zugriff ec h o ev dur :: rest, obj =>
    ec = c ∧ o = obj h.slot ∧
    ∀ st' r, st.schritt (.zugriff ec h o ev dur) = some (st', r) →
      SpurStimmtMitObj st' c rest obj

/-- The empty stand matches the empty `Ref` state under any object map: nothing is live,
    nothing is allocated, every generation is zero. -/
theorem slotStandLeer_entspricht (traeger kapazitaet : Nat) (offen : Bool)
    (dom : Ctx → Domain) (c : Ctx) (obj : Nat → Nat) :
    (SlotStand.leer traeger kapazitaet offen).entspricht (State.empty dom) c obj := by
  refine ⟨fun slot hleb => ?_, fun slot hdead cell hcell => ?_, fun slot => ?_⟩
  · have hfalse : (SlotStand.leer traeger kapazitaet offen).lebend slot = false := rfl
    rw [hfalse] at hleb
    cases hleb
  · have hnone : (State.empty dom).cells (obj slot) = none := rfl
    rw [hnone] at hcell
    cases hcell
  · rfl

/-- The empty `Ref` state reserves nothing. -/
theorem slotStandLeer_reserviert (dom : Ctx → Domain) (obj : Nat → Nat) :
    SlotBereichReserviert (State.empty dom) obj := by
  intro b cell hcell _ slot _
  have hnone : (State.empty dom).cells b = none := rfl
  rw [hnone] at hcell
  cases hcell

/-- The empty stand holds the slot word layout vacuously: no slot is live. -/
theorem slotStandLeer_layout (traeger kapazitaet : Nat) (offen : Bool)
    (dom : Ctx → Domain) (obj : Nat → Nat) :
    SlotLayoutEingehalten (SlotStand.leer traeger kapazitaet offen) (State.empty dom)
      obj := by
  intro slot hleb cell hcell
  have hfalse : (SlotStand.leer traeger kapazitaet offen).lebend slot = false := rfl
  rw [hfalse] at hleb
  cases hleb

/-- **The image of a disciplined trace is memory-safe.** With the state correspondence,
    reservation, layout and object agreement the §8.4 reference component will carry, every
    `Ref` step of a disciplined slot trace satisfies `memorySafeAt`. Per-step proved above
    (`slotAlloc_bildSicher`, `slotFree_bildSicher`, `slotZugriff_bildSicher`); the induction
    over the trace (`slotBildSicher` in `SlotBild`) also needs correspondence preservation
    per step (M7 with the reference component). The shape condition on accesses is no
    premise: it holds for every emitted access (`schritt_zugriff_bedingung`) and the layout
    match follows from it with `SlotLayoutEingehalten`. -/
def SlotBildSicherAussage : Prop :=
  ∀ (st : SlotStand) (spur : List SlotEreignis) (s : State) (c : Ctx) (obj : Nat → Nat),
    SlotInvariante st → st.entspricht s c obj → SlotBereichReserviert s obj →
    ObjekteDisjunkt obj → SlotLayoutEingehalten st s obj →
    SpurStimmtMitObj st c spur obj →
    ∀ (st' : SlotStand) (rs : List Step), st.lauf spur = some (st', rs) →
      MemorySafe s rs

end Gabbro.Core.Ast.Semantik
