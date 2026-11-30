module

public import Core.Sicherheit.Base.Impl.System.Group.Common
public import Core.Sicherheit.Ref.Properties

/-
  `clockRead` (ExecForm.cpuCycles, Ref.Step.clockRead) is the one external part-3 construct with a
  direct `Ref` step. The step only records an observation and charges no duration, so the projection
  is unchanged. Its error case is the absence of a live acting context; the emitted event is the
  generic no-live-authority error, which `Ref` has no step for (documented gap).
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl.Group

/-- A context may read the clock only while it has a live configuration. -/
def clockReadOk (s : BaseSystem) (c : Ref.Ctx) : Prop := s.contexts c ≠ none

/-- The `clockRead` rule: a `Ref` observation step, or the no-live-context error. -/
def clockReadRule : GroupRule := fun s e t =>
  (∃ c observed, clockReadOk s c ∧ e = some (.ref (.clockRead c observed)) ∧ t = s) ∨
  (∃ c, ¬ clockReadOk s c ∧ e = some (.error .accessWithoutHandle) ∧ t = s)

/-- Set only the `clockRead` field. -/
def clockReadRules (r : GroupRules) : GroupRules := { r with clockRead := clockReadRule }

/-- The obligations for `clockRead`: case split, exact error condition and `toRef` compatibility. -/
def ClockReadAussage : Prop :=
  (∀ s e t, clockReadRule s e t →
      (∃ c observed, clockReadOk s c ∧ e = some (.ref (.clockRead c observed)) ∧ t = s) ∨
      (∃ c, ¬ clockReadOk s c ∧ e = some (.error .accessWithoutHandle) ∧ t = s)) ∧
  (∀ s t, clockReadRule s (some (.error .accessWithoutHandle)) t ↔ t = s ∧ ∃ c, ¬ clockReadOk s c) ∧
  (∀ s e t, clockReadRule s e t →
      (∃ step, BaseEvent.toRefOpt e = some step ∧ t.toRef = s.toRef ∧
        Ref.memorySafeAt s.toRef step ∧ Ref.toctouFreeAt s.toRef step ∧
        Ref.leakFreeAt s.toRef step ∧ Ref.confinementAt s.toRef step ∧
        Ref.cryptoHygienicAt s.toRef step) ∨
      (BaseEvent.toRefOpt e = none ∧ t.toRef = s.toRef))

theorem clockRead : ClockReadAussage := by
  refine ⟨?_, ?_, ?_⟩
  · intro s e t h
    exact h
  · intro s t
    constructor
    · intro h
      rcases h with h | h
      · rcases h with ⟨c, observed, hok, he, ht⟩
        cases he
      · rcases h with ⟨c, hnot, he, ht⟩
        exact ⟨ht, ⟨c, hnot⟩⟩
    · intro h
      rcases h.2 with ⟨c, hnot⟩
      exact Or.inr ⟨c, hnot, rfl, h.1⟩
  · intro s e t h
    rcases h with h | h
    · rcases h with ⟨c, observed, hok, he, ht⟩
      left
      refine ⟨.clockRead c observed, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [he]
        rfl
      · rw [ht]
        rfl
      · simp only [Ref.memorySafeAt]
      · simp only [Ref.toctouFreeAt]
      · simp only [Ref.leakFreeAt]
      · simp only [Ref.confinementAt]
      · simp only [Ref.cryptoHygienicAt]
    · rcases h with ⟨c, hnot, he, ht⟩
      right
      refine ⟨?_, ?_⟩
      · rw [he]
        rfl
      · rw [ht]

end Gabbro.Core.Base.Impl.Group
