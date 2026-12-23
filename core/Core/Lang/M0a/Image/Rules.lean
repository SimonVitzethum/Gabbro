module

public import Core.Lang.M0a.Image.Read
public import Core.Lang.M0a.Image.Shape

/-
  The rules of the translation to machine S. The first form of a text is its header, which has no code, with the lines
  of context `0`, whose template is the image of their tree; so the code of context `0` begins at address `0`. A line
  without a rule makes the form a call with a number the contract has not, an effect no text has: only refused texts
  have such a line (`accepted_hasRules`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref
open Gabbro.Core

/-- The header of a text, with its last line end, and the code lines. -/
def splitText (text : String) : String × String :=
  let r := cutLines (headerLen text) text.toList
  (String.ofList r.1, String.ofList r.2)

/-- The number of the call that stands for a line without a rule: the contract has none with it. -/
def noCall : Nat := 12

/-- The code of a form with a line without a rule. -/
def noRule : SCode := plain [.movRI .rax noCall, .syscall, .jmp 2]

/-- The code of a form of the text. -/
def template (form : String) : SCode := (readCode (splitText form).2).elim noRule KCode.fullImage

/-- The rules of the translation to machine S. -/
def srules : S.Rules := rules template

theorem srules_forms (text : String) : srules.forms text = formsOf text := rfl

theorem srules_template : srules.template = template := by rw [srules, rules]

/-- The private memory of the image of a text, in whole pages. -/
def ownMemory (text : String) : Option (Nat × Nat) :=
  (readCode (splitText text).2).bind fun k =>
    if k.slots = 0 then none else some (ownBase, (8 * k.slots + 4095) / 4096 * 4096)

end Gabbro.Core.Lang.M0a
