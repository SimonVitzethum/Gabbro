module

public import Core.Sicherheit.Base.Den.Soundness
public import Core.Sicherheit.Base.Impl.Satisfiable

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- The callee whose return is the visible result of the two calls in the fourteen-step witness.
    Its denotational evaluation is a returned outcome, so the run of Impl/Satisfiable is a witness of
    the denotational semantics as well. -/
theorem witnessCallee_satisfiable :
    Den witnessFunctions (DenSubject.braced calleeBody (DenEnv.ofEnv leereUmgebung))
      ((.returned (some ⟨.int 0 0, (Expr.lit 0 : Expr [] (.int 0 0)).wert leereUmgebung⟩)) :
        Outcome (some (.int 0 0)) []) := by
  let inner : Outcome (some (.int 0 0)) [] :=
    .returned (some ⟨.int 0 0, (Expr.lit 0 : Expr [] (.int 0 0)).wert leereUmgebung⟩)
  have hblock : Den witnessFunctions (DenSubject.block calleeBodyBlock (DenEnv.ofEnv leereUmgebung)) inner := by
    apply Den.blockAbrupt
    · apply Den.core
      apply Den.returnValueOk
      rfl
    · apply Outcome.propagate.returned
  change Den witnessFunctions (DenSubject.braced (BBraced.braces calleeBodyBlock)
    (DenEnv.ofEnv leereUmgebung)) inner
  exact Den.braces (functions := witnessFunctions) calleeBodyBlock
    (DenEnv.ofEnv leereUmgebung) inner hblock

end Gabbro.Core.Base.Den

end
