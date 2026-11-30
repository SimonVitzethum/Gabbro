module

public import Core.Sicherheit.Base.Impl.Env
public import Core.Sicherheit.Base.Impl.Run

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- A runtime value paired with its type witness, in the denotational namespace. This is the value
    domain of a returned outcome; it is definitionally the same carrier as the small-step slot. -/
abbrev DenValue := Sigma fun ty : Ty .value => Wert ty

/-- An environment packaged with its (implicitly indexed) scope. Only abrupt break outcomes carry
    one opaquely, because the environment of a break is supplied by the loop that consumes it. -/
structure EnvPack where
  {scope : Scope}
  env : Umgebung scope

/-- The result domain of the second semantics, indexed by the scope in which a normal completion
    leaves its environment. A normal completion carries the environment after its bindings; a return
    carries its value; a break carries its label and the environment captured at the break; an error
    carries the model's closing reason. A break is an abrupt outcome consumed by an enclosing
    labelled construct; at the top level it becomes an overflow error. -/
inductive Outcome (result : Option (Ty .value)) : Scope → Type where
  | normal : Umgebung scope → Outcome result scope
  | returned (value : Option DenValue) : Outcome result scope
  | broke (label : Identifier) (pack : EnvPack) : Outcome result scope
  | error (kind : Abschluss) : Outcome result scope

/-- Propagate an abrupt outcome through a statement whose trailing scope differs from the scope in
    which the abrupt outcome arose. A normal outcome cannot be propagated this way: a statement that
    completes normally must run the statements that follow it. -/
inductive Outcome.propagate {result : Option (Ty .value)} {middle after : Scope} :
    Outcome result middle → Outcome result after → Prop where
  | returned (value : Option DenValue) : Outcome.propagate (.returned value) (.returned value)
  | broke (label : Identifier) (pack : EnvPack) : Outcome.propagate (.broke label pack) (.broke label pack)
  | error (kind : Abschluss) : Outcome.propagate (.error kind) (.error kind)

theorem Outcome.propagate_det {result : Option (Ty .value)} {middle after : Scope}
    {inside outer other : Outcome result middle}
    (left : Outcome.propagate inside outer) (right : Outcome.propagate inside other) : outer = other := by
  cases left <;> cases right <;> rfl

/-- Restrict a normal environment from an inner scope back to the scope outside a binder prefix.
    Abrupt outcomes pass through unchanged: a matching loop supplies its own environment when it
    consumes a break, exactly as the small-step mark does. This is a function of the outcome alone;
    it never inspects a small-step configuration. -/
def Outcome.shrink {result : Option (Ty .value)} {before after : Scope}
    (bindings : List Binding) (identity : after = bindings ++ before)
    (inside : Outcome result after) : Outcome result before :=
  match inside with
  | .normal envInner => .normal (Umgebung.schrumpfe bindings (identity ▸ envInner))
  | .returned value => .returned value
  | .broke label pack => .broke label pack
  | .error kind => .error kind

/-- The terminal configuration of a statement run as a whole starts in its own frame with an empty
    outer continuation. This is the only bridge from a denotational statement to an operational run;
    it does not use `baseStep`. -/
def startOfStmt {result : Option (Ty .value)} {before after : Scope}
    (stmt : BStmt result before after) (env : Umgebung before) (functions : List BFunction) : BaseConfig :=
  mk env (BCont.cons (BFrame.block (BBlock.step stmt BBlock.done)) .nil) .running functions

/-- Read the outcome of a configuration whose continuation is empty. A held configuration is an
    error, a finished one is a return, and a running one with no frames is a normal completion. -/
def Outcome.ofConfig (c : BaseConfig) : Outcome result c.scope :=
  match c.status with
  | .done value => .returned value
  | .held reason => .error reason
  | .running => .normal c.env

end Gabbro.Core.Base.Den

end
