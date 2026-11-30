module

public import Core.Sicherheit.Base.Impl.System.Group.ClockRead
public import Core.Sicherheit.Base.External

/-
  `persist` (Katalog.Dauerhaft.PersistEreignis) has six durability steps: write, flush, durable,
  discard, fence and crash. `Ref` has no durability step, so the success side is invisible to `Ref`
  (a stutter) and the error side is the no-live-context error, also without a `Ref` step. The report
  to the lead names the missing `Ref` extension: durability and crash steps.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl.Group

/-- A context may perform a durability step only while it has a live configuration. -/
def persistOk (s : BaseSystem) (c : Ref.Ctx) (_step : BDurabilityStep) : Prop :=
  s.contexts c ≠ none

/-- The `persist` rule: a `Ref`-invisible durability step or the no-live-context error. -/
def persistRule : GroupRule := fun s e t =>
  (∃ c step, persistOk s c step ∧ e = none ∧ t = s) ∨
  (∃ c step, ¬ persistOk s c step ∧ e = some (.error .accessWithoutHandle) ∧ t = s)

/-- Set only the `persist` field. -/
def persistRules (r : GroupRules) : GroupRules := { r with persist := persistRule }

/-- Obligations for `persist`: case split, exact error condition, unchanged projection and frame. -/
def PersistAussage : Prop :=
  (∀ s e t, persistRule s e t →
      (∃ c step, persistOk s c step ∧ e = none ∧ t = s) ∨
      (∃ c step, ¬ persistOk s c step ∧ e = some (.error .accessWithoutHandle) ∧ t = s)) ∧
  (∀ s t, persistRule s (some (.error .accessWithoutHandle)) t ↔
      t = s ∧ ∃ c step, ¬ persistOk s c step) ∧
  (∀ s e t, persistRule s e t → BaseEvent.toRefOpt e = none ∧ t.toRef = s.toRef) ∧
  (∀ s t, persistRule s none t →
      t.contexts = s.contexts ∧ t.domain = s.domain ∧ t.status = s.status ∧ t.shared = s.shared)

theorem persist : PersistAussage := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s e t h
    exact h
  · intro s t
    constructor
    · intro h
      rcases h with h | h
      · rcases h with ⟨c, step, hok, he, ht⟩
        cases he
      · rcases h with ⟨c, step, hnot, he, ht⟩
        exact ⟨ht, ⟨c, step, hnot⟩⟩
    · intro h
      rcases h.2 with ⟨c, step, hnot⟩
      exact Or.inr ⟨c, step, hnot, rfl, h.1⟩
  · intro s e t h
    rcases h with h | h
    · rcases h with ⟨c, step, hok, he, ht⟩
      rw [he]
      exact ⟨rfl, by rw [ht]⟩
    · rcases h with ⟨c, step, hnot, he, ht⟩
      rw [he]
      exact ⟨rfl, by rw [ht]⟩
  · intro s t h
    rcases h with h | h
    · rcases h with ⟨c, step, hok, he, ht⟩
      rw [ht]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rcases h with ⟨c, step, hnot, he, ht⟩
      cases he

end Gabbro.Core.Base.Impl.Group
