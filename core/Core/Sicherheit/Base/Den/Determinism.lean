module

public import Core.Sicherheit.Base.Den.Eval

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-- A normal outcome cannot be the source of an abrupt propagation. This is the local uniqueness
    fact used by the sequential and loop rules when one branch completes normally. -/
theorem Outcome.propagate_normal_false {result : Option (Ty .value)} {middle after : Scope}
    {env : Umgebung middle} {outcome : Outcome result after}
    (prop : Outcome.propagate (.normal env) outcome) : False := by
  cases prop

end Gabbro.Core.Base.Den

end
