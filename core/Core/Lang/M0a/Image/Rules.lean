module

public import Core.Lang.M0a.Image.Read
public import Core.Lang.M0a.Image.Shape

/-
  The rules of the translation to machine S. A text has two forms: its header, which has no code, and its code lines,
  whose template is the image of their tree. So the code begins at address `0` and at the line the header names as the
  entry of context `0`. A text that is no core text has no code.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref
open Gabbro.Core

/-- The header of a text, with its last line end, and the code lines. -/
def splitText (text : String) : String × String :=
  let r := cutLines (headerLen text) text.toList
  (String.ofList r.1, String.ofList r.2)

/-- The code of a form of the text. -/
def template (form : String) : SCode := (readCode form).elim [] KCode.fullImage

/-- The rules of the translation to machine S. -/
def srules : S.Rules := rules template

/-- The private memory of the image of a text, in whole pages. -/
def ownMemory (text : String) : Option (Nat × Nat) :=
  (readCode (splitText text).2).bind fun k =>
    if k.slots = 0 then none else some (ownBase, (8 * k.slots + 4095) / 4096 * 4096)

end Gabbro.Core.Lang.M0a
