module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- Entering a well-formed direct call places the callee body below the call-return frame, which is
    exactly where the braced-body subject starts under that continuation. -/
theorem callDirect_start_eq_braced {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} (callee : DirectCall before) (env : DenEnv before) (fn : BFunction)
    (calleeEnv : DenEnv fn.parameters.reverse)
    (found : findFunction functions callee.name = some fn)
    (bound : bindArgsFor env.toEnv callee.args fn.parameters =
      (some calleeEnv.toEnv : Option (Umgebung fn.parameters.reverse))) :
    ∀ rest : BCont before,
      startOfSubject (DenSubject.core (result := result) (.callDirect callee) env) rest functions =
      startOfSubject (DenSubject.braced fn.body calleeEnv)
        (BCont.cons (.callReturnVoid env.toEnv
          (restCont (BBlock.done : BBlock result before before) rest))
          (restCont (BBlock.done : BBlock result before before) rest)) functions := by
  intro rest
  cases hbody : fn.body with
  | braces block =>
      unfold startOfSubject
      simp only [stepCore, found, Option.getD, enterDirect, bound, enterBraced, mk, hbody]
      congr

end Gabbro.Core.Base.Den

end
