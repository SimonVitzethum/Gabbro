module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- Entering a well-formed binding call places the callee body below the bind-return frame, exactly
    where the braced-body subject starts under that continuation. -/
theorem bindCall_start_eq_braced {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} (name : Identifier)
    (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name) (written : WrittenType)
    (valid : written.valid before) (call : DirectCall before) (env : DenEnv before) (fn : BFunction)
    (calleeEnv : DenEnv fn.parameters.reverse)
    (found : findFunction functions call.name = some fn)
    (bound : bindArgsFor env.toEnv call.args fn.parameters =
      (some calleeEnv.toEnv : Option (Umgebung fn.parameters.reverse))) :
    ∀ rest : BCont (written.binding name false false :: before),
      startOfSubject (DenSubject.core (result := result)
        (.bindCall name ordinary written valid call) env) rest functions =
      startOfSubject (DenSubject.braced fn.body calleeEnv)
        (BCont.cons (.callReturnBind env.toEnv (written.binding name false false)
          (BBlock.done : BBlock result (written.binding name false false :: before)
            (written.binding name false false :: before)) rest)
          (restCont (BBlock.done : BBlock result (written.binding name false false :: before)
            (written.binding name false false :: before)) rest)) functions := by
  intro rest
  cases hbody : fn.body with
  | braces block =>
      unfold startOfSubject
      simp only [stepCore, findFunction, found, Option.getD, bindArgsFor, bound, enterBraced, mk, hbody]
      congr
      rfl

end Gabbro.Core.Base.Den

end
