module

public import Core.Trusted.Proofs.Bridge.Control.Active2

/-
  How a step of `Ref` changes the cells: an allocation creates one at its base, an end changes only the
  life state of one, and nothing else touches them. So a cell keeps its size, generation, owner, label,
  kind and purpose from its allocation on.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Two cells agree on everything but their life state. -/
def SameCell (c1 c2 : Cell) : Prop :=
  c1.size = c2.size ∧ c1.gen = c2.gen ∧ c1.owner = c2.owner ∧ c1.label = c2.label ∧ c1.kind = c2.kind ∧
    c1.purpose = c2.purpose

theorem sameCell_refl (c : Cell) : SameCell c c := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sameCell_state (c : Cell) (st : CellState) : SameCell { c with state := st } c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sameCell_symm {c1 c2 : Cell} (h : SameCell c1 c2) : SameCell c2 c1 :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

/-- An update of one cell by a change of its life state. -/
theorem upd_map_cell {f : Loc → Option Cell} {a b : Loc} {st : CellState} {cell : Cell}
    (h : upd f a ((f a).map fun (c : Cell) => { c with state := st }) b = some cell) :
    ∃ cell0, f b = some cell0 ∧ SameCell cell cell0 := by
  unfold upd at h
  split at h
  · next hb =>
      subst hb
      cases hfa : f b with
      | none =>
          rw [hfa] at h
          cases h
      | some c0 =>
          rw [hfa] at h
          cases h
          exact ⟨c0, rfl, sameCell_state c0 st⟩
  · exact ⟨cell, h, sameCell_refl cell⟩

/-- A cell after a step that is no allocation at its base was there before, with the same fields. -/
theorem cells_back {s : State} {r : Step} {b : Loc} {cell : Cell} (h : (Step.apply s r).cells b = some cell)
    (hr : ∀ c size label kind purpose dur, r ≠ .alloc c b size label kind purpose dur) :
    ∃ cell0, s.cells b = some cell0 ∧ SameCell cell cell0 := by
  cases r with
  | alloc c base size label kind purpose dur =>
      by_cases hb : b = base
      · subst hb
        exact absurd rfl (hr c size label kind purpose dur)
      · have he : (Step.apply s (.alloc c base size label kind purpose dur)).cells b = s.cells b := by
          simp only [Step.apply, State.charge, upd, if_neg hb]
        rw [he] at h
        exact ⟨cell, h, sameCell_refl cell⟩
  | free c via dur => exact upd_map_cell h
  | quarantine c via => exact upd_map_cell h
  | revoke c via => exact upd_map_cell h
  | takeBack c via => exact upd_map_cell h
  | _ => exact ⟨cell, h, sameCell_refl cell⟩

/-- A cell before a step is there after it, with the same fields, unless the step allocates at its base. -/
theorem cells_keep {s : State} {r : Step} {b : Loc} {cell : Cell} (h : s.cells b = some cell)
    (hr : ∀ c size label kind purpose dur, r ≠ .alloc c b size label kind purpose dur) :
    ∃ cell', (Step.apply s r).cells b = some cell' ∧ SameCell cell' cell := by
  have hmap : ∀ (a : Loc) (st : CellState),
      ∃ cell', upd s.cells a ((s.cells a).map fun (c : Cell) => { c with state := st }) b = some cell' ∧
        SameCell cell' cell := by
    intro a st
    unfold upd
    split
    · next hb =>
        subst hb
        rw [h]
        exact ⟨_, rfl, sameCell_state cell st⟩
    · exact ⟨cell, h, sameCell_refl cell⟩
  cases r with
  | alloc c base size label kind purpose dur =>
      by_cases hb : b = base
      · subst hb
        exact absurd rfl (hr c size label kind purpose dur)
      · refine ⟨cell, ?_, sameCell_refl cell⟩
        simp only [Step.apply, State.charge, upd, if_neg hb]
        exact h
  | free c via dur => exact hmap via.loc .freed
  | quarantine c via => exact hmap via.loc .quarantined
  | revoke c via => exact hmap via.loc .quarantined
  | takeBack c via => exact hmap via.loc .quarantined
  | _ => exact ⟨cell, h, sameCell_refl cell⟩

/-- The cell an allocation creates at its base. -/
theorem cells_alloc {s : State} {c base size label purpose dur : Nat} {kind : Kind} :
    (Step.apply s (.alloc c base size label kind purpose dur)).cells base =
      some ⟨size, s.dom c, (s.cells base).elim 0 (fun cell => cell.gen + 1), label, kind, purpose, .live⟩ := by
  simp only [Step.apply, State.charge, upd, if_pos rfl, ↓reduceIte]

end Gabbro.Core.Bridge
