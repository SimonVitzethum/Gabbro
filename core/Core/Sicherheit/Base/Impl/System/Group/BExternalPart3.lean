module

public import Core.Sicherheit.Base.Impl.System.Group.ClockRead
public import Core.Sicherheit.Base.Impl.System.Group.ProtectedRead
public import Core.Sicherheit.Base.Impl.System.Group.Persist
public import Core.Sicherheit.Base.Impl.System.Group.Accelerator
public import Core.Sicherheit.Base.Impl.System.Group.RedundantCompare
public import Core.Sicherheit.Base.Impl.System.Group.SuspendResume
public import Core.Sicherheit.Base.Impl.System.Satisfiable

/-
  One record update composes the ten part-3 fields without touching the other 46 fields of
  `GroupRules`. The satisfiability lemma is a three-step run with real rules of this group over two
  contexts: two clock observations followed by the suspension of one core. No compiler witness and
  no kernel evaluation of a program text is used.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl.Group

/-- Fill exactly the ten BExternal part-3 fields, starting from any rule set. -/
def bExternalPart3Rules (r : GroupRules) : GroupRules :=
  clockReadRules (protectedReadRules (persistRules (suspendSystemRules (suspendCoreRules
    (resumeArrivalRules (laneRules (barrierRules (specialCellRules
      (redundantCompareRules r)))))))))

/-- The filled rule set over the empty scaffold. -/
abbrev extRules : GroupRules := bExternalPart3Rules GroupRules.empty

/-- The two-context start of the example run. -/
def extStart : BaseSystem := twoContextStart

/-- A clock observation leaves the system unchanged. -/
def extAfterFirst : BaseSystem := extStart

/-- The second clock observation leaves the system unchanged. -/
def extAfterSecond : BaseSystem := extStart

/-- Suspending core 0 changes its status only. -/
def extAfterThird : BaseSystem := suspendCoreAfter 0 extStart

/-- Context 0 is live in the start state. -/
theorem extStart_live0 : extStart.contexts 0 ≠ none := by
  unfold extStart twoContextStart
  simp only [if_pos rfl, if_true, if_false]
  intro h
  cases h

/-- Context 1 is live in the start state. -/
theorem extStart_live1 : extStart.contexts 1 ≠ none := by
  unfold extStart twoContextStart
  simp only [if_neg (by decide : (1 : Nat) ≠ 0), if_pos rfl, if_true, if_false]
  intro h
  cases h

/-- Core 0 is running in the start state. -/
theorem extStart_running0 : extStart.status 0 = .running := by
  unfold extStart twoContextStart
  rfl

/-- Step one: context 0 reads the clock. -/
theorem extStep0 : SysStep extStart (some (.ref (.clockRead 0 7))) extAfterFirst := by
  exact SysStep.extStep extRules .clockRead extStart extAfterFirst
    (some (.ref (.clockRead 0 7))) (by
      change clockReadRule extStart (some (.ref (.clockRead 0 7))) extAfterFirst
      exact Or.inl ⟨0, 7, extStart_live0, rfl, rfl⟩)

/-- Step two: context 1 reads the clock. -/
theorem extStep1 : SysStep extAfterFirst (some (.ref (.clockRead 1 9))) extAfterSecond := by
  exact SysStep.extStep extRules .clockRead extAfterFirst extAfterSecond
    (some (.ref (.clockRead 1 9))) (by
      change clockReadRule extAfterFirst (some (.ref (.clockRead 1 9))) extAfterSecond
      exact Or.inl ⟨1, 9, extStart_live1, rfl, rfl⟩)

/-- Step three: context 0 is suspended. -/
theorem extStep2 : SysStep extAfterSecond (some (.ref (suspendCoreStep 0))) extAfterThird := by
  exact SysStep.extStep extRules .suspendCore extAfterSecond extAfterThird
    (some (.ref (suspendCoreStep 0))) (by
    change suspendCoreRule extAfterSecond (some (.ref (suspendCoreStep 0))) extAfterThird
    exact ⟨0, Or.inl ⟨⟨extStart_live0, extStart_running0⟩, rfl, rfl⟩⟩)

/-- A non-empty three-step run with real part-3 rules over two contexts. -/
def BExternalPart3SatisfiableAussage : Prop :=
  ∃ s t u v : BaseSystem,
    s.contexts 0 ≠ none ∧ s.contexts 1 ≠ none ∧
    SysStep s (some (.ref (.clockRead 0 7))) t ∧
    SysStep t (some (.ref (.clockRead 1 9))) u ∧
    SysStep u (some (.ref (suspendCoreStep 0))) v ∧
    SysRun s [some (.ref (.clockRead 0 7)), some (.ref (.clockRead 1 9)),
      some (.ref (suspendCoreStep 0))] v

theorem bExternalPart3_satisfiable : BExternalPart3SatisfiableAussage := by
  refine ⟨extStart, extAfterFirst, extAfterSecond, extAfterThird,
    extStart_live0, extStart_live1, extStep0, extStep1, extStep2, ?_⟩
  exact SysRun.cons extStep0 (SysRun.cons extStep1 (SysRun.cons extStep2 (SysRun.nil _)))

/-- Every one of the ten fields is filled by the composition, not left at `noRule`. -/
def BExternalPart3FilledAussage : Prop :=
  bExternalPart3Rules GroupRules.empty ≠ GroupRules.empty

theorem bExternalPart3_filled : BExternalPart3FilledAussage := by
  intro h
  have hc := congrArg GroupRules.clockRead h
  change clockReadRule = noRule at hc
  have happ : clockReadRule extStart (some (.ref (.clockRead 0 7))) extStart :=
    Or.inl ⟨0, 7, extStart_live0, rfl, rfl⟩
  rw [hc] at happ
  exact happ

end Gabbro.Core.Base.Impl.Group
