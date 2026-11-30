module

public import Core.Ast.LowLevel.Exec.CodeIn.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.CodeIn

open Gabbro.Core.Text

/-- Every placement prints to exactly its canonical token production. -/
def CodeInPrintAussage : Prop :=
  ∀ (form : CodeInForm) (tree : CodeInTree form),
    tree.production (tree.printPieces.map PrintedToken.value)

/-- Scope resolution never invents a code item, state or handler. -/
def CodeInElaborateAussage : Prop :=
  ∀ (form : CodeInForm) (tree : CodeInTree form) (scope : CodeInScope)
    (op : CodeInInstruction),
    elaborateCodeIn scope tree = some op → CodeInElaborationResult tree scope op

/-- The checker decision is sound and complete for its written conditions. -/
def CodeInAdmissibleAussage : Prop :=
  (∀ s code state, codeInAdmissible s code state = true →
      s.codeItems.contains code = true ∧ s.states.contains state = true ∧ placedIn s code = none) ∧
  (∀ s code state, s.codeItems.contains code = true ∧ s.states.contains state = true ∧
      placedIn s code = none → codeInAdmissible s code state = true)

/-- A refused placement takes the else channel with an unchanged frame. -/
def CodeInElseAussage : Prop :=
  ∀ s code state handler, codeInAdmissible s code state = false →
    evaluateCodeIn s code state handler = some (s, .elseCode handler)

/-- An admitted placement records the state for the code item and advances the
    program point. -/
def CodeInPlacedAussage : Prop :=
  ∀ s code state handler, codeInAdmissible s code state = true →
    evaluateCodeIn s code state handler =
      some ({ s with pc := s.pc + 1, placed := (code, state) :: s.placed }, .placed)

/-- The held code items and states are authority bound to the frame: a placement
    cannot change them in either channel. -/
def CodeInFrameAussage : Prop :=
  ∀ s code state handler outcome, evaluateCodeIn s code state handler = some outcome →
    outcome.1.codeItems = s.codeItems ∧ outcome.1.states = s.states

/-- A non-degenerate instance: an admitted placement reaches the else-free
    placed channel. No compiler run and no witness program is involved. -/
def CodeInSatisfiableAussage : Prop :=
  ∃ op s outcome,
    op = .place 0 0 0 ∧ CodeInInstruction.evaluate op s = some outcome ∧
      outcome.2 = .placed

/-- The complete proved statement of the single L4.2 form. -/
def CodeInFormAussage : Prop :=
  CodeInPrintAussage ∧ CodeInElaborateAussage ∧ CodeInSatisfiableAussage

/-- The complete proved packet of the L4.2 family. -/
def CodeInAussage : Prop :=
  CodeInFormAussage ∧ CodeInAdmissibleAussage ∧ CodeInElseAussage ∧
    CodeInPlacedAussage ∧ CodeInFrameAussage

end Gabbro.Core.Ast.LowLevel.CodeIn
