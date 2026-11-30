module

public import Core.Sicherheit.Base.Impl.System.ToRef
public import Core.Sicherheit.Base.Impl.Satisfiable

/-
  Joint satisfiability of the system premises without a witness run of a compiler: two contexts,
  each with one checked core step from `Impl/Satisfiable`, interleaved in both orders by `SysStep`.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- Two contexts with the same initial core configuration and one core step each. -/
def twoContextStart : BaseSystem :=
  { contexts := fun c => if c = 0 then some c0 else if c = 1 then some c0 else none
    domain := fun c => c
    status := fun _ => .running
    shared := Shared.empty (fun c => c) }

/-- State after the first context has taken its core step. -/
def afterFirstContext : BaseSystem := twoContextStart.withContext 0 c1

/-- State after both contexts have taken their core step. -/
def afterSecondContext : BaseSystem := afterFirstContext.withContext 1 c1

/-- The first context steps without touching the second context or the shared state. -/
theorem firstContextStep : SysStep twoContextStart none afterFirstContext := by
  exact SysStep.local twoContextStart afterFirstContext 0 c0 c1
    (by rfl) (by rfl) step_c0
    (by
      intro d hd
      simp only [afterFirstContext, BaseSystem.withContext, Ref.upd, if_neg hd])
    rfl rfl rfl

/-- The second context steps after the first, again with no shared change and no event. -/
theorem secondContextStep : SysStep afterFirstContext none afterSecondContext := by
  exact SysStep.local afterFirstContext afterSecondContext 1 c0 c1
    (by rfl) (by rfl) step_c0
    (by
      intro d hd
      simp only [afterSecondContext, BaseSystem.withContext, Ref.upd, if_neg hd])
    rfl rfl rfl

/-- A non-empty run of two core steps, one from each of two contexts. -/
def BaseSystemSatisfiableAussage : Prop :=
  ∃ (s t u : BaseSystem),
    s.contexts 0 = some c0 ∧ s.contexts 1 = some c0 ∧
    SysStep s none t ∧ t.contexts 0 = some c1 ∧ t.contexts 1 = some c0 ∧
    SysStep t none u ∧ u.contexts 0 = some c1 ∧ u.contexts 1 = some c1 ∧
    SysRun s [none, none] u

theorem baseSystem_satisfiable : BaseSystemSatisfiableAussage := by
  refine ⟨twoContextStart, afterFirstContext, afterSecondContext, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · exact firstContextStep
  · rfl
  · rfl
  · exact secondContextStep
  · rfl
  · rfl
  · exact SysRun.cons firstContextStep (SysRun.cons secondContextStep (SysRun.nil _))

end Gabbro.Core.Base.Impl
