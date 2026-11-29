module

public import Core.Sicherheit.Base.Impl.Eval

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-- Construct a configuration from its fields. -/
def mk {scope : Scope} (env : Umgebung scope) (rest : BCont scope) (status : BStatus)
    (functions : List BFunction) : BaseConfig := { env := env, rest := rest, status := status, functions := functions }

/-- Halt a running configuration at a reason. -/
def halt {scope : Scope} (env : Umgebung scope) (rest : BCont scope) (functions : List BFunction)
    (reason : Abschluss) : BaseConfig := mk env rest (.held reason) functions

/-- Advance the current block with a new environment. -/
def advance {result : Option (Ty .value)} {before after : Scope}
    (env : Umgebung before) (block : BBlock result before after) (outerRest : BCont after)
    (status : BStatus) (functions : List BFunction) : Option BaseConfig :=
  some (mk env (BCont.cons (BFrame.block block) outerRest) status functions)

/-- Enter a structured braced body below an already-built continuation. -/
def enterBraced {result : Option (Ty .value)} {scope after : Scope}
    (block : BBlock result scope after) (below : BCont scope) (env : Umgebung scope)
    (status : BStatus) (functions : List BFunction) : Option BaseConfig :=
  let bs := BBlock.bindings block
  let identity := BBlock.bindings_append block
  some (mk env (BCont.cons (BFrame.block block) (BCont.cons (BFrame.braced bs identity) below))
    status functions)

/-- Look up a named function. -/
def findFunction (functions : List BFunction) (name : Identifier) : Option BFunction :=
  functions.find? (fun fn => fn.name.val == name.val)

/-- Integer bounds of a type, defaulting to zero for non-integers. -/
def intLo : Ty .value → Int
  | .int lo _ => lo
  | _ => 0

def intHi : Ty .value → Int
  | .int _ hi => hi
  | _ => 0

/-- Bind an integer into a range-typed local. -/
def intBindingValue {lo hi : Int} (value : Int) (insideLo : lo ≤ value) (insideHi : value ≤ hi) :
    Zahl lo hi := ⟨value, insideLo, insideHi⟩

/-- The component types of a record local. -/
def recordTypes {scope : Scope} {name : List Char} {labels : List Identifier}
    {types : List (Ty .value)} (_ref : Local scope (recordValueType name labels types)) :
    List (Ty .value) := types

/-- Evaluate a Boolean expression to a runtime Boolean. -/
def exprBool {scope : Scope} (env : Umgebung scope) (expression : Expr scope .bool) : Bool :=
  expression.wert env

/-- The binder introduced by a present option branch. -/
def optionBinder (binder : Identifier) {count : Nat} (_payload : Wert (indexType count)) :
    Binding := ⟨binder, indexType count, false, false, false⟩

/-- The carrier count of an option initializer. -/
def initializerCount {scope : Scope} {count : Nat} (_value : OptionInitializer scope count) : Nat := count

/-- The carrier count of an option-valued expression. -/
def optionCountOf {scope : Scope} {count : Nat} (_value : Expr scope (indexOptionType count)) : Nat := count

/-- Build the continuation that runs a block and then its outer continuation. -/
def restCont {result : Option (Ty .value)} {before after : Scope}
    (block : BBlock result before after) (outerRest : BCont after) : BCont before :=
  BCont.cons (BFrame.block block) outerRest

/-- Construct a present carrier index option. -/
def optionPresent {count : Nat} (value : Wert (indexType count)) : Wert (indexOptionType count) := by
  unfold indexOptionType variantLayout
  exact Sum.inl value

/-- Construct an absent carrier index option. -/
def optionAbsent {count : Nat} : Wert (indexOptionType count) := by
  unfold indexOptionType variantLayout
  exact Sum.inr (Sum.inl PUnit.unit)

/-- The payload of a present carrier index option. -/
def optionPayload {count : Nat} (value : Wert (indexOptionType count)) :
    Option (Wert (indexType count)) := by
  unfold indexOptionType variantLayout at value
  cases value with
  | inl payload => exact some payload
  | inr rest => exact none

/-- One step of a core construct: one rule per constructor, with explicit error steps. -/
def stepCore {result : Option (Ty .value)} {before middle after : Scope}
    (env : Umgebung before) (functions : List BFunction)
    (form : BCore result before middle) (rest : BBlock result middle after)
    (outerRest : BCont after) : Option BaseConfig :=
  match form with
  | .letImmutable name _ value =>
      let binding : Binding := ⟨name, exprType value, false, false, false⟩
      advance (Umgebung.erweitere env binding (value.wert env)) rest outerRest .running functions
  | .letMutable name _ written _ value fits =>
      let binding := written.binding name true false
      let widened := Wert.widen (exprType value) written.type fits (value.wert env)
      advance (Umgebung.erweitere env binding widened) rest outerRest .running functions
  | .letMutableValue name _ value =>
      let binding : Binding := ⟨name, exprType value, true, false, false⟩
      advance (Umgebung.erweitere env binding (value.wert env)) rest outerRest .running functions
  | .assign ref _ _ value fits =>
      if exprDividesByZero env value then some (halt env (restCont rest outerRest)
        functions .ungueltigerWert)
      else advance (Umgebung.update ref (Wert.widen (exprType value) _ fits (value.wert env)) env)
        rest outerRest .running functions
  | .assignField ref _ _ _ index written value fits =>
      if exprDividesByZero env value then some (halt env (restCont rest outerRest)
        functions .ungueltigerWert)
      else
        let old := env ref
        let types := recordTypes ref
        let widened := Wert.widen (exprType value) (types.get index) fits (value.wert env)
        advance (Umgebung.update ref (tupleSet types index widened old) env)
          rest outerRest .running functions
  | .ite condition yes no =>
      let chosen := if exprBool env condition then yes else no
      match chosen with
      | .braces block => enterBraced block (restCont rest outerRest)
          env .running functions
  | .variantMatch value _ =>
      if exprDividesByZero env value then some (halt env (restCont rest outerRest)
        functions .ungueltigerWert)
      else some (halt env (restCont rest outerRest) functions .ungueltigerWert)
  | .optionMatch value binder _ someBranch noneBranch =>
      match optionPayload (value.wert env) with
      | some payload =>
          match someBranch with
          | .braces block =>
              let binding := optionBinder binder payload
              let below := BCont.cons (BFrame.braced [binding] (by rfl))
                (restCont rest outerRest)
              let extended : Umgebung (binding :: before) := Umgebung.erweitere env binding payload
              enterBraced block below extended .running functions
      | none =>
          match noneBranch with
          | .braces block => enterBraced block (restCont rest outerRest)
              env .running functions
  | .whileMeasure condition measure body =>
      if !(exprBool env condition) then advance env rest outerRest .running functions
      else
        let next := measureValue env measure
        match body with
        | .braces block =>
            let below := BCont.cons (BFrame.loop condition measure body next)
              (restCont rest outerRest)
            enterBraced block below env .running functions
  | .forRange _ _ _ _ _ _ _ =>
      advance env rest outerRest .running functions
  | .forever label body =>
      match body with
      | .braces block =>
          let below :=
            match label with
            | some l => BCont.cons (BFrame.foreverLoop body)
                (BCont.cons (BFrame.breakMark l [] rfl) (restCont rest outerRest))
            | none => BCont.cons (BFrame.foreverLoop body) (restCont rest outerRest)
          enterBraced block below env .running functions
  | .callDirect callee =>
      match findFunction functions callee.name with
      | none => some (halt env (restCont rest outerRest)
          functions (.ungueltigerRuf callee.name))
      | some _ => advance env rest outerRest .running functions
  | .callIndirect target _ =>
      let n := (target.wert env).wert.toNat
      match functions[n]? with
      | none => some (halt env (restCont rest outerRest)
          functions .ungueltigerWert)
      | some _ => advance env rest outerRest .running functions
  | .returnValue declared value fits =>
      let widened := Wert.widen (exprType value) _ fits (value.wert env)
      some (mk env (restCont rest outerRest) (.done (some ⟨_, widened⟩)) functions)
  | .returnVoid _ =>
      some (mk env (restCont rest outerRest) (.done none) functions)
  | .break _ => some (mk env (restCont rest outerRest) (.held (.ueberlauf none)) functions)
  | .letTuple pattern _ _ value =>
      let slots := tupleNamedSlots pattern (tupleTypes value) (value.wert env)
      match prependSlots env slots (pattern.bindings (tupleTypes value)) with
      | none => some (mk env .nil (.held .ungueltigerWert) functions)
      | some extended => advance extended rest outerRest .running functions
  | .letOption mutable name _ _ _ initializer =>
      let count := initializerCount initializer
      let binding : Binding := ⟨name, indexOptionType count, mutable, false, false⟩
      let value : Wert (indexOptionType count) :=
        match initializer with
        | .absent => optionAbsent
        | .present expression fits =>
            optionPresent (Wert.widen (exprType expression) (indexType _) fits (expression.wert env))
      advance (Umgebung.erweitere env binding value) rest outerRest .running functions
  | .bindCall .. => some (mk env .nil (.held .ungueltigerWert) functions)
  | .returnOption .. => some (mk env .nil (.held .ungueltigerWert) functions)
  | .narrowElse .. => some (mk env .nil (.held .ungueltigerWert) functions)

/-- One step of a statement. -/
def stepStmt {result : Option (Ty .value)} {before middle after : Scope}
    (env : Umgebung before) (functions : List BFunction)
    (stmt : BStmt result before middle) (rest : BBlock result middle after)
    (outerRest : BCont after) : Option BaseConfig :=
  match stmt with
  | .empty => advance env rest outerRest .running functions
  | .seq first second => advance env (BBlock.step first (BBlock.step second rest)) outerRest
      .running functions
  | .core form => stepCore env functions form rest outerRest
  | .memory _ | .concurrency _ | .external _ | .security _ =>
      some (mk env .nil (.held .ungueltigerWert) functions)

/-- One step of the current block. -/
def stepBlock {result : Option (Ty .value)} {before after : Scope}
    (env : Umgebung before) (functions : List BFunction)
    (current : BBlock result before after) (outerRest : BCont after) : Option BaseConfig :=
  match current with
  | .done => some (mk env outerRest .running functions)
  | .step stmt rest => stepStmt env functions stmt rest outerRest

/-- One step of the top continuation frame. -/
def stepFrame {outer inner : Scope} (env : Umgebung inner) (functions : List BFunction)
    (frame : BFrame outer inner) (outerRest : BCont outer) : Option BaseConfig :=
  match frame with
  | .block current => stepBlock env functions current outerRest
  | .braced bindings identity =>
      let restricted : Umgebung outer := Umgebung.schrumpfe bindings (transportEnv identity env)
      some (mk restricted outerRest .running functions)
  | .loop condition measure body remaining =>
      if !(exprBool env condition) then some (mk env outerRest .running functions)
      else
        let next := measureValue env measure
        if next >= remaining then
          some (halt env outerRest functions .ungueltigerWert)
        else
          match body with
          | .braces block => enterBraced block (BCont.cons (BFrame.loop condition measure body next)
              outerRest) env .running functions
  | .foreverLoop body =>
      match body with
      | .braces block => enterBraced block (BCont.cons (BFrame.foreverLoop body) outerRest)
          env .running functions
  | .forLoop .. => some (mk env outerRest .running functions)
  | .callReturn _ => some (mk env outerRest .running functions)
  | .breakMark _ bindings identity =>
      let restricted : Umgebung outer := Umgebung.schrumpfe bindings (transportEnv identity env)
      some (mk restricted outerRest .running functions)

/-- The total version of the frame step, used by the deterministic step function. -/
def stepFrameTotal {outer inner : Scope} (env : Umgebung inner) (functions : List BFunction)
    (frame : BFrame outer inner) (outerRest : BCont outer) : BaseConfig :=
  (stepFrame env functions frame outerRest).getD (mk env .nil .running functions)

/-- The deterministic small-step function. A held or finished configuration takes no step. -/
def baseStep (c : BaseConfig) : Option BaseConfig :=
  match c.status with
  | .running =>
      match c.rest with
      | .nil => none
      | .cons frame outer => some (stepFrameTotal c.env c.functions frame outer)
  | _ => none

/-- A step holds iff the deterministic step function computes the successor. -/
def BaseStep (source target : BaseConfig) : Prop := baseStep source = some target

end Gabbro.Core.Base.Impl
