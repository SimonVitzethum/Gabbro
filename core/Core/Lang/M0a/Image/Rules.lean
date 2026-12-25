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

/-- The code of a form of the text: with a header it is that of context `0`, which starts others or is alone; without
    one it is that of a context another one starts. -/
def template (form : String) : SCode :=
  (readCode (splitText form).2).elim noRule fun k =>
    if (splitText form).1.toList.isEmpty then k.workerImage else if k.alone then k.fullImage else k.mainImage

/-- The rules of the translation to machine S. -/
def srules : S.Rules := rules template

theorem srules_forms (text : String) : srules.forms text = formsOf text := rfl

theorem srules_template : srules.template = template := by rw [srules, rules]

/-- The private memory of the image of a text, in whole pages: that of context `0`, and that of each context it
    starts, and the words of the locks. All of it is memory the program has, so the header counts it. -/
def ownMemory (text : String) : Option (Nat × Nat) :=
  (readCode (splitText ((formsOf text).headD "")).2).bind fun k =>
    if k.room = 0 then none else some (ownBase, pageBytes k.room + 8 * workerWords * ((formsOf text).length - 1))

/-- The words of it the image keeps for each lock: the number the next thread gets, and the number the lock serves. The
    place of what the lock guards is no part of the lock. Context `0` takes every lock, so its lines say which there
    are; lock `0` is the gate. -/
def lockMemory (text : String) : List (Nat × Nat × Nat) :=
  (readCode (splitText ((formsOf text).headD "")).2).elim [] fun k =>
    (List.range k.latchEnd).map fun l => (l, 8 * lockWord l, 16)

end Gabbro.Core.Lang.M0a
