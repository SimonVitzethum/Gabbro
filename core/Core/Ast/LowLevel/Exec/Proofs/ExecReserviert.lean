module

public import Core.Ast.LowLevel.Exec.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

/-- The former L4 skeletons are no longer reserved: each has a spelling and an
    elaboration. The four clauses below refute the old blanket refusals; the
    refusal statements and their pins are removed, not kept as legacy. -/

public theorem cpuFormsNichtReserviert :
    (¬ (∀ scope dest feature, elaborateExec scope (ExecTree.cpuCaps dest feature) = none)) ∧
    (¬ (∀ tokens dest feature, ¬ (ExecTree.cpuCaps dest feature).production tokens)) ∧
    (¬ (∀ scope dest, elaborateExec scope (ExecTree.cpuCycles dest) = none)) ∧
    (¬ (∀ tokens dest, ¬ (ExecTree.cpuCycles dest).production tokens)) := by
  let x : Identifier := keywordName 'x' [] (by decide) (by intro c h; cases h)
  let f : Identifier := keywordName 'f' [] (by decide) (by intro c h; cases h)
  let scope : ExecScope := ⟨[], [], [], [], [], [x], [f]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hn := h scope x (some f)
    change (do
      let destination ← List.idxOf? x.val (List.map Subtype.val [x])
      let b ← Option.map some (List.idxOf? f.val (List.map Subtype.val [f]))
      pure (ExecInstruction.readCaps destination b)) = none at hn
    cases hn
  · intro h
    have hn := h [letKeyword, .word x.val, assignment, keyword "cpu", dot,
      keyword "caps", semicolon] x none
    change ¬ ((none.isNone ∧ [letKeyword, .word x.val, assignment, keyword "cpu", dot,
      keyword "caps", semicolon] =
        [letKeyword, .word x.val, assignment, keyword "cpu", dot,
          keyword "caps", semicolon]) ∨
      (∃ g : Identifier, none = some g ∧ [letKeyword, .word x.val, assignment, keyword "cpu", dot,
        keyword "caps", semicolon] =
        [letKeyword, .word x.val, assignment, keyword "cpu", dot, keyword "caps",
          dot, keyword "has", openParen, .word g.val, closeParen, semicolon])) at hn
    exact hn (Or.inl ⟨rfl, rfl⟩)
  · intro h
    have hn := h scope x
    change Option.map ExecInstruction.readCycles (List.idxOf? x.val (List.map Subtype.val [x])) = none at hn
    cases hn
  · intro h
    have hn := h [letKeyword, .word x.val, assignment, keyword "cpu", dot,
      keyword "cycles", semicolon] x
    change ¬ ([letKeyword, .word x.val, assignment, keyword "cpu", dot,
      keyword "cycles", semicolon] =
      [letKeyword, .word x.val, assignment, keyword "cpu", dot,
        keyword "cycles", semicolon]) at hn
    exact hn rfl

/-- The remaining L4 skeletons still have neither spelling nor meaning. -/

@[expose] public def SuspendSystemAbgelehntAussage : Prop :=
  (∀ scope resume arguments failure,
    elaborateExec scope (ExecTree.suspendSystem resume arguments failure) = none) ∧
  ∀ tokens resume arguments failure,
    ¬ (ExecTree.suspendSystem resume arguments failure).production tokens

theorem suspendSystemAbgelehnt : SuspendSystemAbgelehntAussage := by
  refine ⟨?_, ?_⟩
  · intro scope resume arguments failure
    rfl
  · intro tokens resume arguments failure
    simp only [ExecTree.production, not_false_eq_true]

@[expose] public def SuspendCoreAbgelehntAussage : Prop :=
  (∀ scope resume, elaborateExec scope (ExecTree.suspendCore resume) = none) ∧
  ∀ tokens resume, ¬ (ExecTree.suspendCore resume).production tokens

theorem suspendCoreAbgelehnt : SuspendCoreAbgelehntAussage := by
  refine ⟨?_, ?_⟩
  · intro scope resume
    rfl
  · intro tokens resume
    simp only [ExecTree.production, not_false_eq_true]

@[expose] public def ResumeArrivalAbgelehntAussage : Prop :=
  (∀ scope state, elaborateExec scope (ExecTree.resumeArrival state) = none) ∧
  ∀ tokens state, ¬ (ExecTree.resumeArrival state).production tokens

theorem resumeArrivalAbgelehnt : ResumeArrivalAbgelehntAussage := by
  refine ⟨?_, ?_⟩
  · intro scope state
    rfl
  · intro tokens state
    simp only [ExecTree.production, not_false_eq_true]

end Gabbro.Core.Ast.LowLevel
