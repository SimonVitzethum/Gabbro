module

public import Core.Ast.LowLevel.Exec.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

/-- The former L4 skeletons are no longer reserved: each has a spelling and an
    elaboration. The four clauses below refute the old blanket refusals; the
    refusal statements and their pins are removed, not kept as legacy. -/

private def capsElseName : Identifier :=
  keywordName 'h' [] (by decide) (by intro c h; cases h)

private def capsStateName : Identifier :=
  keywordName 's' [] (by decide) (by intro c h; cases h)

public theorem cpuFormsNichtReserviert :
    (¬ (∀ scope dest feature handler,
      elaborateExec scope (ExecTree.cpuCaps dest feature handler) = none)) ∧
    (¬ (∀ tokens dest feature handler, ¬ (ExecTree.cpuCaps dest feature handler).production tokens)) ∧
    (¬ (∀ scope dest, elaborateExec scope (ExecTree.cpuCycles dest) = none)) ∧
    (¬ (∀ tokens dest, ¬ (ExecTree.cpuCycles dest).production tokens)) := by
  let x : Identifier := keywordName 'x' [] (by decide) (by intro c h; cases h)
  let f : Identifier := keywordName 'f' [] (by decide) (by intro c h; cases h)
  let scope : ExecScope := ⟨[capsStateName], [], [], [(capsElseName, capsStateName)], [], [x], [f]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hn := h scope x (some f) capsElseName
    change (do
      let destination ← List.idxOf? x.val (List.map Subtype.val [x])
      let b ← Option.map some (List.idxOf? f.val (List.map Subtype.val [f]))
      let handler ← List.idxOf? capsElseName.val (List.map Subtype.val [capsElseName])
      pure (ExecInstruction.readCaps destination b handler)) = none at hn
    cases hn
  · intro h
    have hn := h [letKeyword, .word x.val, assignment, keyword "cpu", dot,
      keyword "caps", keyword "else", .word capsElseName.val, semicolon] x none capsElseName
    change ¬ ((none.isNone ∧ [letKeyword, .word x.val, assignment, keyword "cpu", dot,
      keyword "caps", keyword "else", .word capsElseName.val, semicolon] =
        [letKeyword, .word x.val, assignment, keyword "cpu", dot,
          keyword "caps", keyword "else", .word capsElseName.val, semicolon]) ∨
      (∃ g : Identifier, none = some g ∧ [letKeyword, .word x.val, assignment, keyword "cpu", dot,
        keyword "caps", keyword "else", .word capsElseName.val, semicolon] =
        [letKeyword, .word x.val, assignment, keyword "cpu", dot, keyword "caps",
          dot, keyword "has", openParen, .word g.val, closeParen,
          keyword "else", .word capsElseName.val, semicolon])) at hn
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

/-- The three suspend/resume skeletons now have spelling and meaning. The blanket refusals are
    false; their statements and pins are removed, not kept as legacy. -/

private def suspendStateName : Identifier :=
  keywordName 's' [] (by decide) (by intro c h; cases h)

public theorem suspendFormsNichtReserviert :
    (¬ (∀ scope resume arguments failure,
      elaborateExec scope (ExecTree.suspendSystem resume arguments failure) = none)) ∧
    (¬ (∀ tokens resume arguments failure,
      ¬ (ExecTree.suspendSystem resume arguments failure).production tokens)) ∧
    (¬ (∀ scope resume, elaborateExec scope (ExecTree.suspendCore resume) = none)) ∧
    (¬ (∀ tokens resume, ¬ (ExecTree.suspendCore resume).production tokens)) ∧
    (¬ (∀ scope state, elaborateExec scope (ExecTree.resumeArrival state) = none)) ∧
    (¬ (∀ tokens state, ¬ (ExecTree.resumeArrival state).production tokens)) := by
  let x : Identifier := keywordName 'x' [] (by decide) (by intro c h; cases h)
  let f : Identifier := keywordName 'f' [] (by decide) (by intro c h; cases h)
  let h : Identifier := keywordName 'h' [] (by decide) (by intro c h; cases h)
  let scope : ExecScope := ⟨[suspendStateName], [], [], [(f, suspendStateName), (h, suspendStateName)], [], [x], []⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro claim
    have hn := claim scope f [x] h
    have hsome : elaborateExec scope (ExecTree.suspendSystem f [x] h) =
        some (ExecInstruction.suspendSystem 0 [0] 1) := by rfl
    rw [hsome] at hn
    cases hn
  · intro claim
    have hn := claim [keyword "suspend", keyword "system", keyword "resume", keyword "at",
      .word f.val, openParen, .word x.val, closeParen, keyword "else", .word h.val, semicolon]
      f [x] h
    exact hn rfl
  · intro claim
    have hn := claim scope f
    have hsome : elaborateExec scope (ExecTree.suspendCore f) =
        some (ExecInstruction.suspendCore 0) := by rfl
    rw [hsome] at hn
    cases hn
  · intro claim
    have hn := claim [keyword "suspend", keyword "core", keyword "resume", keyword "at",
      .word f.val, semicolon] f
    exact hn rfl
  · intro claim
    have hn := claim scope suspendStateName
    have hsome : elaborateExec scope (ExecTree.resumeArrival suspendStateName) =
        some (ExecInstruction.resumeArrival 0) := by rfl
    rw [hsome] at hn
    cases hn
  · intro claim
    have hn := claim [keyword "resume", keyword "arrival", .word suspendStateName.val,
      semicolon] suspendStateName
    exact hn rfl

end Gabbro.Core.Ast.LowLevel
