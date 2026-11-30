module

public import Core.Sicherheit.Base.Impl.Env

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast

mutual

/-- A continuation frame. `BFrame outer inner` was pushed from scope `outer` and runs in scope
    `inner`; popping it returns to `outer`. There is one frame for a block continuation, one for a
    braced body's scope exit, one for a loop re-entry with its remaining measure, one for a range
    loop, one for an unbounded service loop, one for a `break` mark, and two for a call return. The
    call-return frames carry the caller environment, so unwinding a return needs no transport of the
    callee environment across the unrelated parameter scope. -/
inductive BFrame : Scope → Scope → Type where
  | block {result : Option (Ty .value)} {before after : Scope}
      (current : BBlock result before after) : BFrame after before
  | braced {before after : Scope} (bindings : List Binding)
      (identity : after = bindings ++ before) : BFrame before after
  | loop {result : Option (Ty .value)} {scope : Scope}
      (condition : Expr scope .bool) (measure : Measure scope)
      (body : BBraced result scope) (remaining : Nat) : BFrame scope scope
  | forLoop {result : Option (Ty .value)} {scope : Scope} (binding : Binding)
      (rlo rhi start stop current : Int) (typeEq : binding.type = .int rlo rhi)
      (startLower : rlo ≤ start) (stopUpper : stop ≤ rhi) (fromStart : start ≤ current)
      (body : BBraced result (binding :: scope)) : BFrame scope scope
  | foreverLoop {result : Option (Ty .value)} {scope : Scope}
      (body : BBraced result scope) : BFrame scope scope
  | breakMark (label : Identifier) {scope : Scope} (loopEnv : Umgebung scope) :
      BFrame scope scope
  | callReturnVoid {scope callee : Scope} (callerEnv : Umgebung scope)
      (callerRest : BCont scope) : BFrame scope callee
  | callReturnBind {result : Option (Ty .value)} {scope callee after : Scope}
      (callerEnv : Umgebung scope) (binding : Binding)
      (rest : BBlock result (binding :: scope) after) (outerRest : BCont after) :
      BFrame (binding :: scope) callee

/-- A structured continuation: a cons list of frames whose indices thread the scope. -/
inductive BCont : Scope → Type where
  | nil : BCont scope
  | cons {outer inner : Scope} (frame : BFrame outer inner) (rest : BCont outer) : BCont inner

end

/-- The base machine configuration. The scope is an implicit field: an `Umgebung` is applicable
    to every expression of that scope, and the frames carry the scope changes of structured
    control flow. -/
structure BaseConfig where
  {scope : Scope}
  env : Umgebung scope
  rest : BCont scope
  status : BStatus
  functions : List BFunction

/-- Transport an environment along an equality of scopes. -/
def transportEnv {before after : Scope} (identity : before = after)
    (env : Umgebung before) : Umgebung after := identity ▸ env

end Gabbro.Core.Base.Impl
