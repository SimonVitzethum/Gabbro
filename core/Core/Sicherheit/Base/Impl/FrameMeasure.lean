module

public import Core.Sicherheit.Base.Impl.Step

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-- The remaining-iteration measure of a range frame at its head. Advancing the current index by one
    strictly lowers this measure. -/
def forLoopRemaining (stop current : Int) : Int := stop - current

/-- Whether a continuation holds a range frame with the given endpoint and current index. Frames
    above the matching one are transparent to the search. -/
def HasForLoopFrame (stop current : Int) : {scope : Scope} → BCont scope → Prop
  | _, .nil => False
  | _, .cons frame outer =>
      (match frame with
       | .forLoop _ _ _ _ stop' current' _ _ _ _ _ => stop' = stop ∧ current' = current
       | _ => False) ∨ HasForLoopFrame stop current outer

end Gabbro.Core.Base.Impl

end
