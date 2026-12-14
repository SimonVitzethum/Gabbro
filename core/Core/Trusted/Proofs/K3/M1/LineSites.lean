module

public import Core.Trusted.Proofs.K3.M1.StmtOk
public import Core.Trusted.Proofs.K3.TextCode

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The sites of printed lines: a printed line contributes the effects of its head
  word where the head word names any.
-/

/-- The effects the head word `ask` names. -/
theorem effectsOfWord_ask : effectsOfWord "ask".toList = [.ask] := rfl

/-- The effects the head word `take` names: none. -/
theorem effectsOfWord_take : effectsOfWord "take".toList = [] := rfl

/-- The effects the head word `msgPayload` names: none. -/
theorem effectsOfWord_msgPayload : effectsOfWord "msgPayload".toList = [] := rfl

/-- The effects the head word `const` names: none. -/
theorem effectsOfWord_const : effectsOfWord "const".toList = [] := rfl

/-- The effects the head word `branch` names: none. -/
theorem effectsOfWord_branch : effectsOfWord "branch".toList = [] := rfl

/-- The effects the head word `stop` names: none. -/
theorem effectsOfWord_stop : effectsOfWord "stop".toList = [] := rfl

/-- The sites of the printed line of `.send (.num a) (.num b) label channel rel none`. -/
theorem lineSites_printStmt_send {a b label channel : Nat} {rel : Bool} :
    lineSites (joinWords (printStmt (.send (.num a) (.num b) label channel rel none))) = [[Effect.send]] := by
  have hwords : splitChars (fun ch => !isWordChar ch)
        (joinWords (printStmt (.send (.num a) (.num b) label channel rel none))) =
      printStmt (.send (.num a) (.num b) label channel rel none) :=
    splitChars_joinWords stmtTextOk_send_none.2
  simp only [lineSites, classifyLine_printStmt stmtTextOk_send_none, hwords]
  simp only [printStmt, printOperand, optSuffix, List.map_cons, List.map_nil,
    effectsOfWord_send]

/-- The sites of the printed line of `.jump t`. -/
theorem lineSites_printStmt_jump {t : Nat} : lineSites (joinWords (printStmt (.jump t))) = [] := by
  have hwords : splitChars (fun ch => !isWordChar ch) (joinWords (printStmt (.jump t))) =
      printStmt (.jump t) := splitChars_joinWords stmtTextOk_jump.2
  simp only [lineSites, classifyLine_printStmt stmtTextOk_jump, hwords]
  simp only [printStmt, printOperand, optSuffix, List.map_cons, List.map_nil,
    effectsOfWord_jump]

/-- The sites of the printed line of `.ask (.num q)`. -/
theorem lineSites_printStmt_ask {q : Nat} : lineSites (joinWords (printStmt (.ask (.num q)))) = [[Effect.ask]] := by
  have hwords : splitChars (fun ch => !isWordChar ch) (joinWords (printStmt (.ask (.num q)))) =
      printStmt (.ask (.num q)) := splitChars_joinWords stmtTextOk_ask.2
  simp only [lineSites, classifyLine_printStmt stmtTextOk_ask, hwords]
  simp only [printStmt, printOperand, optSuffix, List.map_cons, List.map_nil,
    effectsOfWord_ask]

/-- The sites of the printed line of `.take (.num m) (.num q)`. -/
theorem lineSites_printStmt_take {m q : Nat} : lineSites (joinWords (printStmt (.take (.num m) (.num q)))) = [] := by
  have hwords : splitChars (fun ch => !isWordChar ch) (joinWords (printStmt (.take (.num m) (.num q)))) =
      printStmt (.take (.num m) (.num q)) := splitChars_joinWords stmtTextOk_take.2
  simp only [lineSites, classifyLine_printStmt stmtTextOk_take, hwords]
  simp only [printStmt, printOperand, optSuffix, List.map_cons, List.map_nil,
    effectsOfWord_take]

/-- The sites of the printed line of `.msgPayload (.num r) (.num m)`. -/
theorem lineSites_printStmt_msgPayload {r m : Nat} :
    lineSites (joinWords (printStmt (.msgPayload (.num r) (.num m)))) = [] := by
  have hwords : splitChars (fun ch => !isWordChar ch) (joinWords (printStmt (.msgPayload (.num r) (.num m)))) =
      printStmt (.msgPayload (.num r) (.num m)) := splitChars_joinWords stmtTextOk_msgPayload.2
  simp only [lineSites, classifyLine_printStmt stmtTextOk_msgPayload, hwords]
  simp only [printStmt, printOperand, optSuffix, List.map_cons, List.map_nil,
    effectsOfWord_msgPayload]

/-- The sites of the printed line of `.const (.num r) n`. -/
theorem lineSites_printStmt_const {r n : Nat} : lineSites (joinWords (printStmt (.const (.num r) n))) = [] := by
  have hwords : splitChars (fun ch => !isWordChar ch) (joinWords (printStmt (.const (.num r) n))) =
      printStmt (.const (.num r) n) := splitChars_joinWords stmtTextOk_const.2
  simp only [lineSites, classifyLine_printStmt stmtTextOk_const, hwords]
  simp only [printStmt, printOperand, optSuffix, List.map_cons, List.map_nil,
    effectsOfWord_const]

/-- The sites of the printed line of `.branch (.num r) t`. -/
theorem lineSites_printStmt_branch {r t : Nat} : lineSites (joinWords (printStmt (.branch (.num r) t))) = [] := by
  have hwords : splitChars (fun ch => !isWordChar ch) (joinWords (printStmt (.branch (.num r) t))) =
      printStmt (.branch (.num r) t) := splitChars_joinWords stmtTextOk_branch.2
  simp only [lineSites, classifyLine_printStmt stmtTextOk_branch, hwords]
  simp only [printStmt, printOperand, optSuffix, List.map_cons, List.map_nil,
    effectsOfWord_branch]

/-- The sites of the printed line of `.stop`. -/
theorem lineSites_printStmt_stop : lineSites (joinWords (printStmt (.stop))) = [] := by
  have hwords : splitChars (fun ch => !isWordChar ch) (joinWords (printStmt (.stop))) =
      printStmt (.stop) := splitChars_joinWords stmtTextOk_stop.2
  simp only [lineSites, classifyLine_printStmt stmtTextOk_stop, hwords]
  simp only [printStmt, printOperand, optSuffix, List.map_cons, List.map_nil,
    effectsOfWord_stop]

end Gabbro.Core.Goal.M1
