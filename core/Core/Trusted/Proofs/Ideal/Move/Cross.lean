module

public import Core.Trusted.Proofs.Ideal.Move.Near

/-
  What a step leaves alone: the words it does not act on (`Step.word_off`), the cells none of whose words it acts on
  (`Step.cells_off`), and the state of a context it passes. And the hidden steps of an instruction: each is an edit of
  memory (`editOf`) that depends on nothing but the words it acts on and the extent of its cell.
-/

@[expose] public section

namespace Gabbro.Core.Ref

theorem not_acts {s : State} {r : Step} {a : Loc} (h : r.actsAt s a = false) {p : Prop} (hp : p → r.actsAt s a = true) :
    ¬ p := fun h1 => Bool.false_ne_true (h.symm.trans (hp h1))

theorem mem_drop {L : List Loc} {p : Loc → Bool} {a : Loc} (h : p a = true) : a ∈ L.filter p ↔ a ∈ L :=
  ⟨fun h1 => (List.mem_filter.mp h1).1, fun h1 => List.mem_filter.mpr ⟨h1, h⟩⟩

/-- A step changes no word it does not act on, and does not settle whether its contents are free. -/
theorem Step.word_off {c : Ctx} {s : State} {r : Step} (hp : r.Passes c) (hi : r.Inside s) {a : Loc}
    (ha : r.actsAt s a = false) : (r.apply s).word a = s.word a ∧ (a ∈ (r.apply s).freshFree ↔ a ∈ s.freshFree) := by
  have single : ∀ {l : Loc}, (l == a) = true → a = l := fun h => (eq_of_beq h).symm
  cases r with
  | crash => cases hp
  | crashWarm => cases hp
  | restore snap => cases hp
  | alloc d base size label kind purpose dur layout exec shape =>
      have hn : ¬ (base ≤ a ∧ a < base + size) := not_acts ha fun h => by
        change (decide (base ≤ a ∧ a < base + size) || false) = true
        rw [decide_eq_true h]; rfl
      refine ⟨if_neg fun h => hn h.2, mem_drop ?_⟩
      rw [decide_eq_false hn]; exact Bool.or_true _
  | allocFresh d base size label kind purpose dur layout exec shape content =>
      have hn : ¬ (base ≤ a ∧ a < base + size) := not_acts ha fun h => by
        change (decide (base ≤ a ∧ a < base + size) || false) = true
        rw [decide_eq_true h]; rfl
      refine ⟨if_neg fun h => hn h.2, ?_⟩
      have h1 : a ∈ s.freshFree.filter (fun l => !decide (base ≤ l ∧ l < base + size)) ↔ a ∈ s.freshFree :=
        mem_drop (by rw [decide_eq_false hn]; rfl)
      change a ∈ (if _ then _ else _) ↔ _
      split
      · exact h1
      · refine ⟨fun h => ?_, fun h => List.mem_append_right _ (h1.mpr h)⟩
        rcases List.mem_append.mp h with h2 | h2
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h2
          exact absurd ⟨Nat.le_add_right .., Nat.add_lt_add_left (List.mem_range.mp hk) _⟩ hn
        · exact h1.mp h2
  | access d via ev auth dur =>
      have hn : ¬ a = ev.loc := not_acts ha fun h => by
        change ((ev.loc == a) || false) = true
        rw [h, beq_self_eq_true]; rfl
      constructor
      · change (if ev.kind.writes = true then upd s.word ev.loc ev.value else s.word) a = _
        split
        · exact if_neg hn
        · rfl
      · change a ∈ (if ev.kind.writes = true then _ else _) ↔ _
        split
        · exact mem_drop (decide_eq_true (Or.inl hn))
        · exact Iff.rfl
  | erase d via =>
      obtain ⟨cell, hcell⟩ := hi
      have hn : ¬ (via.loc ≤ a ∧ a < via.loc + (s.cells via.loc).elim 1 Cell.size) :=
        not_acts ha fun h => covers_acts hcell h
      exact ⟨if_neg hn, mem_drop (by rw [decide_eq_false hn]; rfl)⟩
  | fault l v =>
      have hn : ¬ a = l := not_acts ha fun h => by
        change (false || (l == a)) = true
        rw [h, beq_self_eq_true]; rfl
      exact ⟨if_neg hn, mem_drop (decide_eq_true hn)⟩
  | undWrite l v =>
      have hn : ¬ a = l := not_acts ha fun h => by
        change ((l == a) || false) = true
        rw [h, beq_self_eq_true]; rfl
      exact ⟨if_neg hn, Iff.rfl⟩
  | drainDev l =>
      have hn : ¬ a = l := not_acts ha fun h => by
        change ((l == a) || false) = true
        rw [h, beq_self_eq_true]; rfl
      refine ⟨if_neg hn, ?_⟩
      change a ∈ (s.devPending.find? fun p => p.2.2.loc = l).elim _ _ ↔ _
      cases s.devPending.find? fun p => p.2.2.loc = l with
      | none => exact Iff.rfl
      | some q => exact mem_drop (decide_eq_true hn)
  | drainDevTo d via ev v =>
      have hn : ¬ a = ev.loc := not_acts ha fun h => by
        change ((ev.loc == a) || false) = true
        rw [h, beq_self_eq_true]; rfl
      exact ⟨if_neg hn, mem_drop (decide_eq_true hn)⟩
  | resetDev d => cases ha
  | _ => exact ⟨rfl, Iff.rfl⟩

/-- A cell after a step was the same before it, or all its words are acted on, or it is empty and was empty. -/
def CellOff (s : State) (r : Step) (b : Loc) (cell : Cell) : Prop :=
  s.cells b = some cell ∨ (0 < cell.size ∧ ∀ a, b ≤ a ∧ a < b + cell.size → r.actsAt s a = true) ∨
    (cell.size = 0 ∧ ∃ cell', s.cells b = some cell' ∧ cell'.size = 0)

theorem cell_marked {s : State} {r : Step} {via : Cap} {f : Cell → Cell} (hf : ∀ cell, (f cell).size = cell.size)
    (hr : ∀ cell, s.cells via.loc = some cell → ∀ a, via.loc ≤ a ∧ a < via.loc + cell.size →
        r.actsAt s a = true) {b : Loc}
    {cell : Cell} (h : upd s.cells via.loc ((s.cells via.loc).map f) b = some cell) : CellOff s r b cell := by
  by_cases hb : b = via.loc
  · cases hb
    have h1 : (s.cells via.loc).map f = some cell := (if_pos rfl).symm.trans h
    cases hc : s.cells via.loc with
    | none => rw [hc] at h1; cases h1
    | some cell' =>
        rw [hc] at h1
        have h2 : f cell' = cell := Option.some.inj h1
        have h3 : cell.size = cell'.size := h2 ▸ hf cell'
        rcases Nat.eq_zero_or_pos cell'.size with h4 | h4
        · exact Or.inr (Or.inr ⟨h3.trans h4, cell', hc, h4⟩)
        · refine Or.inr (Or.inl ⟨by rw [h3]; exact h4, fun a ha => hr cell' hc a ?_⟩)
          rw [← h3]; exact ha
  · exact Or.inl ((if_neg hb).symm.trans h)

theorem Step.cells_off {c : Ctx} {s : State} {r : Step} (hp : r.Passes c) (hi : r.Inside s) {b : Loc} {cell : Cell}
    (h : (r.apply s).cells b = some cell) : CellOff s r b cell := by
  have cover : ∀ (via : Cap) (b : Bool) (cell : Cell), s.cells via.loc = some cell →
      ∀ a, via.loc ≤ a ∧ a < via.loc + cell.size → ((match s.cells via.loc with
        | some cell => decide (via.loc ≤ a ∧ a < via.loc + cell.size)
        | none => false) || b) = true := fun via b cell hc a h1 =>
    covers_acts hc ⟨h1.1, by rw [hc]; exact h1.2⟩
  have made : ∀ (base size : Nat) (new : Cell), new.size = size → 0 < size →
      (∀ a, base ≤ a ∧ a < base + size → r.actsAt s a = true) →
      upd s.cells base (some new) b = some cell → CellOff s r b cell := by
    intro base size new hn h0 hr h
    by_cases hb : b = base
    · cases hb
      have h1 : new = cell := Option.some.inj ((if_pos rfl).symm.trans h)
      refine Or.inr (Or.inl ⟨by rw [← h1, hn]; exact h0, fun a ha => hr a ?_⟩)
      rw [← h1, hn] at ha; exact ha
    · exact Or.inl ((if_neg hb).symm.trans h)
  cases r with
  | crash => cases hp
  | crashWarm => cases hp
  | restore snap => cases hp
  | alloc d base size label kind purpose dur layout exec shape =>
      refine made base size _ rfl hi (fun a ha => ?_) h
      change (decide (base ≤ a ∧ a < base + size) || false) = true
      rw [decide_eq_true ha]; rfl
  | allocFresh d base size label kind purpose dur layout exec shape content =>
      refine made base size _ rfl hi (fun a ha => ?_) h
      change (decide (base ≤ a ∧ a < base + size) || false) = true
      rw [decide_eq_true ha]; rfl
  | free d via dur shape =>
      exact cell_marked (f := fun cell => { cell with state := .freed }) (r := .free d via dur shape) (fun _ => rfl)
        (fun cell hc => cover via false cell hc) h
  | quarantine d via shape =>
      exact cell_marked (f := fun cell => { cell with state := .quarantined }) (r := .quarantine d via shape)
          (fun _ => rfl)
        (fun cell hc => cover via false cell hc) h
  | revoke d via shape =>
      exact cell_marked (f := fun cell => { cell with state := .quarantined }) (r := .revoke d via shape) (fun _ => rfl)
        (fun cell hc => cover via false cell hc) h
  | _ => exact Or.inl h

/-- What a step leaves of a context it passes. -/
theorem Step.passes_ctx {c : Ctx} {s : State} {r : Step} (hp : r.Passes c) :
    (r.apply s).dom c = s.dom c ∧ (r.apply s).ended c = s.ended c ∧ (r.apply s).durRegion = s.durRegion ∧
      (∀ a, (r.apply s).sharedCells.contains a = false → s.sharedCells.contains a = false) ∧
      ∀ p, (r.apply s).revoked.contains p = false → s.revoked.contains p = false := by
  have grow : ∀ (A : List Loc) (a : Loc), (A ++ s.sharedCells).contains a = false →
      s.sharedCells.contains a = false := fun A a h => by
    refine Bool.eq_false_iff.mpr fun h1 => Bool.false_ne_true (h.symm.trans ?_)
    exact List.contains_iff_mem.mpr (List.mem_append_right _ (List.contains_iff_mem.mp h1))
  cases r with
  | crash => cases hp
  | crashWarm => cases hp
  | restore snap => cases hp
  | spawn d c' dm => exact ⟨if_neg (Ne.symm hp), rfl, rfl, fun _ h => h, fun _ h => h⟩
  | switchDomain c' dm shp => exact ⟨if_neg (Ne.symm hp), rfl, rfl, fun _ h => h, fun _ h => h⟩
  | endCtx c' shp => exact ⟨rfl, if_neg (Ne.symm hp), rfl, fun _ h => h, fun _ h => h⟩
  | preempt d c' shp => exact ⟨rfl, if_neg (Ne.symm hp), rfl, fun a h => grow _ a h, fun _ h => h⟩
  | grant d d' cap auth shp => exact ⟨rfl, rfl, rfl, fun a h => grow [cap.loc] a h, fun _ h => h⟩
  | share d d' cap shp => exact ⟨rfl, rfl, rfl, fun a h => grow [cap.loc] a h, fun _ h => h⟩
  | revoke c' via shp =>
      refine ⟨rfl, rfl, rfl, fun _ h => h, fun p h => Bool.eq_false_iff.mpr fun h1 =>
        Bool.false_ne_true (h.symm.trans ?_)⟩
      exact List.contains_iff_mem.mpr (List.mem_cons_of_mem _ (List.contains_iff_mem.mp h1))
  | _ => exact ⟨rfl, rfl, rfl, fun _ h => h, fun _ h => h⟩

/-- Every step but a crash and a restore lets a running context run. -/
theorem Step.started_mono {c : Ctx} {s : State} {r : Step} (h1 : r ≠ .crash) (h2 : r ≠ .crashWarm)
    (h3 : ∀ snap, r ≠ .restore snap) (h : s.started c = true) : (r.apply s).started c = true := by
  cases r with
  | crash => exact absurd rfl h1
  | crashWarm => exact absurd rfl h2
  | restore snap => exact absurd rfl (h3 snap)
  | spawn d c' dm =>
      change (if c = c' then true else s.started c) = true
      split
      · rfl
      · exact h
  | _ => exact h

end Gabbro.Core.Ref
