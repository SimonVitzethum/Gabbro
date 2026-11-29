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

/-- The non-negative value of a loop measure. -/
def measureValue {scope : Scope} (env : Umgebung scope) (measure : Measure scope) : Nat :=
  (measure.expression.wert env).wert.toNat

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
      if exprDividesByZero env value then some (halt env (BCont.cons (BFrame.block rest) outerRest)
        functions .ungueltigerWert)
      else advance (Umgebung.update ref (Wert.widen (exprType value) _ fits (value.wert env)) env)
        rest outerRest .running functions
  | .assignField ref _ _ _ index written value fits =>
      if exprDividesByZero env value then some (halt env (BCont.cons (BFrame.block rest) outerRest)
        functions .ungueltigerWert)
      else
        let old := env ref
        let types := recordTypes ref
        let widened := Wert.widen (exprType value) (types.get index) fits (value.wert env)
        advance (Umgebung.update ref (tupleSet types index widened old) env)
          rest outerRest .running functions
  | .ite condition yes no =>
      let chosen := if condition.wert env then yes else no
      match chosen with
      | .braces block => enterBraced block outerRest env .running functions
  | .variantMatch value _ =>
      if exprDividesByZero env value then some (halt env (BCont.cons (BFrame.block rest) outerRest)
        functions .ungueltigerWert)
      else some (halt env (BCont.cons (BFrame.block rest) outerRest) functions .ungueltigerWert)
  | .optionMatch value binder _ someBranch noneBranch =>
      match (value.wert env : Sum (Wert (indexType _)) PUnit) with
      | .inl payload =>
          match someBranch with
          | .braces block =>
              let binding : Binding := ⟨binder, indexType _, false, false, false⟩
              let extended := Umgebung.erweitere env binding payload
              enterBraced block outerRest extended .running functions
      | .inr _ =>
          match noneBranch with
          | .braces block => enterBraced block outerRest env .running functions
  | .whileMeasure condition measure body =>
      if !(condition.wert env) then advance env rest outerRest .running functions
      else
        let next := measureValue env measure
        if next = 0 then some (halt env (BCont.cons (BFrame.block rest) outerRest)
          functions .ungueltigerWert)
        else
          match body with
          | .braces block =>
              enterBraced block (BCont.cons (BFrame.loop condition measure body next) outerRest)
                env .running functions
  | .forRange name _ lo hi _ _ body =>
      let start := (lo.wert env).wert
      let stop := (hi.wert env).wert
      if start < stop then
        match body with
        | .braces block =>
            let low := intLo (exprType lo)
            let high := intHi (exprType hi)
            let binding := rangeBinding name (min low high) (max high low)
            let value : Wert (rangeType (min low high) (max high low)) :=
              ⟨start, by omega, by omega⟩
            let extended := Umgebung.erweitere env binding (by
              simpa only [binding, rangeBinding, rangeType] using value)
            enterBraced block (BCont.cons (BFrame.forLoop binding stop start body) outerRest)
              extended .running functions
      else advance env rest outerRest .running functions
  | .forever label body =>
      match body with
      | .braces block =>
          let mark : BFrame before before := BFrame.breakMark label [] rfl
          enterBraced block (BCont.cons (BFrame.foreverLoop body) (BCont.cons mark outerRest))
            env .running functions
  | .callDirect callee =>
      match findFunction functions callee.name with
      | none => some (halt env (BCont.cons (BFrame.block rest) outerRest)
          functions (.ungueltigerRuf callee.name))
      | some fn =>
          match bindArgs env callee.args fn.parameters with
          | none => some (halt env (BCont.cons (BFrame.block rest) outerRest)
              functions (.ungueltigerRuf callee.name))
          | some extended =>
              match fn.body with
              | .braces block =>
                  let ret : BFrame _ _ := BFrame.callReturn (none : Option (Local _ PUnit))
                  enterBraced block (BCont.cons ret outerRest) extended .running functions
  | .callIndirect target arguments =>
      let n := (target.wert env).wert.toNat
      match functions[n]? with
      | none => some (halt env (BCont.cons (BFrame.block rest) outerRest)
          functions .ungueltigerWert)
      | some fn =>
          match bindArgs env arguments fn.parameters with
          | none => some (halt env (BCont.cons (BFrame.block rest) outerRest)
              functions .ungueltigerWert)
          | some extended =>
              match fn.body with
              | .braces block =>
                  let ret : BFrame _ _ := BFrame.callReturn (none : Option (Local _ PUnit))
                  enterBraced block (BCont.cons ret outerRest) extended .running functions
  | .returnValue declared value fits =>
      let widened := Wert.widen (exprType value) _ fits (value.wert env)
      some (mk env (BCont.cons (BFrame.block rest) outerRest) (.done (some ⟨_, widened⟩)) functions)
  | .returnVoid _ =>
      some (mk env (BCont.cons (BFrame.block rest) outerRest) (.done none) functions)
  | .break _ => some (halt env (BCont.cons (BFrame.block rest) outerRest) functions .ueberlauf)
  | .letTuple pattern _ _ value =>
      let slots := tupleNamedSlots pattern (tupleTypes value) (value.wert env)
      match prependSlots env slots (pattern.bindings (tupleTypes value)) with
      | none => some (halt env (BCont.cons (BFrame.block rest) outerRest) functions .ungueltigerWert)
      | some extended => advance extended rest outerRest .running functions
  | .letOption mutable name _ _ _ initializer =>
      let binding : Binding := ⟨name, indexOptionType _, mutable, false, false⟩
      let value : Wert (indexOptionType _) :=
        match initializer with
        | .absent => .inr PUnit.unit
        | .present expression fits =>
            .inl (Wert.widen (exprType expression) (indexType _) fits (expression.wert env))
      advance (Umgebung.erweitere env binding value) rest outerRest .running functions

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
      some (halt env (BCont.cons (BFrame.block rest) outerRest) functions .ungueltigerWert)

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
      let restricted := Umgebung.schrumpfe bindings (transportEnv identity env)
      some (mk restricted outerRest .running functions)
  | .loop condition measure body remaining =>
      if !(condition.wert env) then some (mk env outerRest .running functions)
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
  | .forLoop binding stop current body =>
      let next := current + 1
      if next < stop then
        match body with
        | .braces block =>
            let low := intLo binding.type
            let high := intHi binding.type
            let value : Zahl low high := ⟨next, by omega, by omega⟩
            let extended := Umgebung.erweitere env binding (by
              simpa only [Binding.type] using value)
            enterBraced block (BCont.cons (BFrame.forLoop binding stop next body) outerRest)
              extended .running functions
      else some (mk env outerRest .running functions)
  | .callReturn _ => some (mk env outerRest .running functions)
  | .breakMark _ bindings identity =>
      let restricted := Umgebung.schrumpfe bindings (transportEnv identity env)
      some (mk restricted outerRest .running functions)

/-- The deterministic small-step function. A held or finished configuration takes no step. -/
def baseStep (c : BaseConfig) : Option BaseConfig :=
  match c.status with
  | .running =>
      match c.rest with
      | .nil => none
      | .cons frame outer => stepFrame c.env c.functions frame outer
  | _ => none

/-- A step holds iff the deterministic step function computes the successor. -/
def BaseStep (from to : BaseConfig) : Prop := baseStep from = some to

end Gabbro.Core.Base.Impl
