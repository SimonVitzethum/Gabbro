module

public import Core.Sicherheit.Base.Impl.System.Group.Common

/-
  `redundantCompare` (Inventory.Further.m6f) is the constant-time comparison of two cell values.
  `Ref` has no compare step (already listed as a gap in `Ref/Properties.lean`), so success stutters
  in `Ref` and the error side is the no-live-cell/no-live-context error, also without a `Ref` step.
  The report to the lead names the missing `Ref` extension: a constant-time compare step.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl.Group

/-- A redundant comparison needs a live context and two live cells to compare. -/
def redundantCompareOk (c : Ref.Ctx) (a b : Ref.Loc) (s : BaseSystem) : Prop :=
  s.contexts c ≠ none ∧ (∃ cell, s.shared.cells a = some cell) ∧
  (∃ cell, s.shared.cells b = some cell)

/-- A comparison changes no state. -/
def redundantCompareFrameP (s t : BaseSystem) : Prop :=
  t.contexts = s.contexts ∧ t.domain = s.domain ∧ t.status = s.status ∧ t.shared = s.shared

/-- The `redundantCompare` rule. -/
def redundantCompareRule : GroupRule := fun s e t =>
  ∃ c a b, invisibleRule (redundantCompareOk c a b) (fun s => s) .accessWithoutHandle s e t

/-- Set only the `redundantCompare` field. -/
def redundantCompareRules (r : GroupRules) : GroupRules :=
  { r with redundantCompare := redundantCompareRule }

/-- Obligations for `redundantCompare`. -/
def RedundantCompareAussage : Prop :=
  (∀ s e t, redundantCompareRule s e t →
      ∃ c a b, (redundantCompareOk c a b s ∧ e = none ∧ t = s) ∨
                (¬ redundantCompareOk c a b s ∧ e = some (.error .accessWithoutHandle) ∧ t = s)) ∧
  (∀ s t, redundantCompareRule s (some (.error .accessWithoutHandle)) t ↔
      t = s ∧ ∃ c a b, ¬ redundantCompareOk c a b s) ∧
  (∀ s e t, redundantCompareRule s e t → BaseEvent.toRefOpt e = none ∧ t.toRef = s.toRef) ∧
  (∀ s t, redundantCompareRule s none t → redundantCompareFrameP s t)

theorem redundantCompare : RedundantCompareAussage := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s e t h
    rcases h with ⟨c, a, b, h⟩
    exact ⟨c, a, b, h⟩
  · intro s t
    constructor
    · intro h
      rcases h with ⟨c, a, b, h⟩
      have h' := (invisibleRule_error_iff (redundantCompareOk c a b) (fun s => s)
        .accessWithoutHandle s t).1 h
      exact ⟨h'.1, ⟨c, a, b, h'.2⟩⟩
    · intro h
      rcases h.2 with ⟨c, a, b, hnot⟩
      exact ⟨c, a, b, (invisibleRule_error_iff (redundantCompareOk c a b) (fun s => s)
        .accessWithoutHandle s t).2 ⟨h.1, hnot⟩⟩
  · intro s e t h
    rcases h with ⟨c, a, b, h⟩
    exact invisibleRule_toRef (redundantCompareOk c a b) (fun s => s) .accessWithoutHandle
      (fun s => rfl) s t e h
  · intro s t h
    rcases h with ⟨c, a, b, h⟩
    rcases h with h | h
    · rw [h.2.2]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · cases h.2.1

end Gabbro.Core.Base.Impl.Group
