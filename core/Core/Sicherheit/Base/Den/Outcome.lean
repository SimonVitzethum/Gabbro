module

public import Core.Sicherheit.Base.Impl.Env
public import Core.Sicherheit.Base.Impl.Run

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- The environment of a denotational subject or outcome, with its type binder made explicit.
     `Umgebung` stores that binder implicitly, which eta-expands in an index and defeats dependent
     elimination when two denotational derivations of the same subject are compared. Holding it in a
     structure with an explicit binder keeps subjects and outcomes first-class indices; the round-trip
     maps connect it to the operational environment used by evaluation and by the small-step machine. -/
structure DenEnv (scope : Scope) where
  get : (type : Ty .value) → Local scope type → Wert type

/-- Wrap an operational environment as a denotational one. -/
def DenEnv.ofEnv (env : Umgebung scope) : DenEnv scope :=
  ⟨fun type ref => env (type := type) ref⟩

/-- Read a denotational environment as an operational one. -/
def DenEnv.toEnv (env : DenEnv scope) : Umgebung scope :=
  fun {type} ref => env.get type ref

/-- A denotational environment coerces to the operational one wherever the latter is expected. -/
instance : Coe (DenEnv scope) (Umgebung scope) := ⟨DenEnv.toEnv⟩

/-- The operational round trip is the identity at every local. -/
theorem DenEnv.toEnv_ofEnv_apply (env : Umgebung scope) {ty : Ty .value}
    (ref : Local scope ty) : DenEnv.toEnv (DenEnv.ofEnv env) ref = env ref := rfl

/-- The denotational round trip is the identity at every local. -/
theorem DenEnv.ofEnv_toEnv_get (env : DenEnv scope) (ty : Ty .value)
    (ref : Local scope ty) : (DenEnv.ofEnv (DenEnv.toEnv env)).get ty ref = env.get ty ref := rfl

/-- Denotational environments that agree at every local are equal. -/
theorem DenEnv.ext_get {a b : DenEnv scope}
    (h : ∀ ty (ref : Local scope ty), a.get ty ref = b.get ty ref) : a = b := by
  cases a
  cases b
  congr
  funext ty ref
  exact h ty ref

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
  | normal : DenEnv scope → Outcome result scope
  | returned (value : Option DenValue) : Outcome result scope
  | broke (label : Identifier) (pack : EnvPack) : Outcome result scope
  | error (kind : Abschluss) : Outcome result scope

/-- An outcome with its scope packed away. `Den` is indexed by this pack rather than by the scoped
    outcome itself, so a dependent elimination on two derivations compares only the subject and a
    single opaque index; it never has to solve equations between computed scope expressions. -/
structure OutcomePack (result : Option (Ty .value)) where
  scope : Scope
  out : Outcome result scope

/-- A scoped outcome coerces to its pack wherever the opaque index is expected. -/
instance outcomePackCoe {result : Option (Ty .value)} {scope : Scope} :
    CoeHTCT (Outcome result scope) (OutcomePack result) := ⟨fun out => ⟨scope, out⟩⟩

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
  | .normal envInner =>
      .normal (DenEnv.ofEnv (Umgebung.schrumpfe bindings (identity ▸ envInner.toEnv)))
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
  | .running => .normal (DenEnv.ofEnv c.env)

end Gabbro.Core.Base.Den

end
