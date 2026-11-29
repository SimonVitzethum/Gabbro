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
def halt (c : BaseConfig) (reason : Abschluss) : BaseConfig :=
  mk c.env c.rest (.held reason) c.functions

/-- Advance the current block with a new environment. -/
def advance {result : Option (Ty .value)} {before after finalScope : Scope}
    (env : Umgebung before) (block : BBlock result before after) (outerRest : BCont after)
    (status : BStatus) (functions : List BFunction) : Option BaseConfig :=
  some (mk env (BCont.cons (BFrame.block block) outerRest) status functions)

/-- Enter a structured braced body: push the call/loop frame, its scope exit and the body block. -/
def enterBraced {result : Option (Ty .value)} {scope after : Scope}
    (below : BCont scope) (block : BBlock result scope after) (base : BCont scope)
    (env : Umgebung scope) (status : BStatus) (functions : List BFunction) : Option BaseConfig :=
  let bs := BBlock.bindings block
  let identity := BBlock.bindings_append block
  some (mk env
    (BCont.cons (BFrame.block block)
      (BCont.cons (BFrame.braced bs identity) (BCont.cons below base))) status functions)

/-- Look up a named function. -/
def findFunction (functions : List BFunction) (name : Identifier) : Option BFunction :=
  functions.find? (fun fn => fn.name.val == name.val)

/-- Bind an integer into a range-typed local. -/
def intBindingValue {lo hi : Int} (binding : Binding) (value : Int)
    (lower : binding.type = .int lo hi) (insideLo : lo ≤ value) (insideHi : value ≤ hi) :
    Wert binding.type :=
  cast (congrArg Wert lower.symm) ⟨value, insideLo, insideHi⟩

/-- The unit type has no integer bounds; `forLoop` uses the range interval of a binding. -/
def Ty.intLo : Ty .value → Int
  | .int lo _ => lo
  | _ => 0

def Ty.intHi : Ty .value → Int
  | .int _ hi => hi
  | _ => 0

/-- The deterministic small-step function. A held or finished configuration takes no step. -/
def baseStep (c : BaseConfig) : Option BaseConfig :=
  match c.status with
  | .running =>
      match c.rest with
      | .nil => none
      | .cons frame outer => stepFrame c frame outer
  | _ => none

/-- One step of the top continuation frame. -/
def stepFrame (c : BaseConfig) {outer inner : Scope} (frame : BFrame outer inner)
    (outerRest : BCont outer) : Option BaseConfig :=
  match frame with
  | .block current => stepBlock c current outerRest
  | .braced bindings identity =>
      let env' := Umgebung.schrumpfe bindings (transportEnv identity c.env)
      some (mk env' outerRest c.status c.functions)
  | .loop condition measure body remaining =>
      if !(condition.wert c.env) then
        some (mk c.env outerRest c.status c.functions)
      else
        let next := measureValue c.env measure
        if next >= remaining then
          some (halt c .abstieg)
        else
          match body with
          | .braces block => enterBraced (BFrame.loop condition measure body next) block outerRest
              c.env c.status c.functions
  | .foreverLoop body =>
      match body with
      | .braces block => enterBraced (BFrame.foreverLoop body) block outerRest
          c.env c.status c.functions
  | .forLoop binding stop current body =>
      let next := current + 1
      if next < stop then
        match body with
        | .braces block =>
            let lo := min binding.type.intLo binding.type.intHi
            let hi := max binding.type.intLo binding.type.intHi
            let value := intBindingValue binding next (by rfl) (by omega) (by omega)
            let extended := Umgebung.erweitere c.env binding value
            let bs := BBlock.bindings block
            let identity := BBlock.bindings_append block
            some (mk extended
              (BCont.cons (BFrame.block block)
                (BCont.cons (BFrame.braced bs identity)
                  (BCont.cons (BFrame.forLoop binding stop next body) outerRest)))
              c.status c.functions)
      else some (mk c.env outerRest c.status c.functions)
  | .callReturn _ => some (mk c.env outerRest c.status c.functions)
  | .breakMark label bindings identity =>
      some (mk (Umgebung.schrumpfe bindings (transportEnv identity c.env)) outerRest c.status c.functions)

/-- One step of the current block. -/
def stepBlock (c : BaseConfig) {result : Option (Ty .value)} {before after : Scope}
    (current : BBlock result before after) (outerRest : BCont after) : Option BaseConfig :=
  match current with
  | .done => some (mk c.env outerRest c.status c.functions)
  | .step stmt rest => stepStmt c stmt rest outerRest

/-- One step of a statement. -/
def stepStmt (c : BaseConfig) {result : Option (Ty .value)} {before middle after : Scope}
    (stmt : BStmt result before middle) (rest : BBlock result middle after)
    (outerRest : BCont after) : Option BaseConfig :=
  match stmt with
  | .empty => advance c.env rest outerRest c.status c.functions
  | .seq first second => advance c.env (BBlock.step first (BBlock.step second rest)) outerRest
      c.status c.functions
  | .core form => stepCore c form rest outerRest
  | .memory _ | .concurrency _ | .external _ | .security _ =>
      some (halt c .ungueltigerWert)

/-- The component types of a record local. -/
def recordTypes {scope : Scope} {name : List Char} {labels : List Identifier}
    {types : List (Ty .value)} (_ref : Local scope (recordValueType name labels types)) :
    List (Ty .value) := types

/-- One step of a core construct: one rule per constructor, with explicit error steps. -/
def stepCore (c : BaseConfig) {result : Option (Ty .value)} {before middle after : Scope}
    (form : BCore result before middle) (rest : BBlock result middle after)
    (outerRest : BCont after) : Option BaseConfig :=
  match form with
  | .letImmutable name _ value =>
      let binding : Binding := ⟨name, exprType value, false, false, false⟩
      advance (Umgebung.erweitere c.env binding (value.wert c.env)) rest outerRest c.status c.functions
  | .letMutable name _ written _ value fits =>
      let binding := written.binding name true false
      let widened := Wert.widen (exprType value) written.type fits (value.wert c.env)
      advance (Umgebung.erweitere c.env binding widened) rest outerRest c.status c.functions
  | .letMutableValue name _ value =>
      let binding : Binding := ⟨name, exprType value, true, false, false⟩
      advance (Umgebung.erweitere c.env binding (value.wert c.env)) rest outerRest c.status c.functions
  | .assign ref _ _ value fits =>
      if exprDividesByZero c.env value then some (halt c .ungueltigerWert)
      else advance (Umgebung.update ref (Wert.widen (exprType value) _ fits (value.wert c.env)) c.env)
        rest outerRest c.status c.functions
  | .assignField ref _ _ _ index written value fits =>
      if exprDividesByZero c.env value then some (halt c .ungueltigerWert)
      else
        let old := c.env ref
        let widened := Wert.widen (exprType value) (recordTypes ref) fits (value.wert c.env)
        advance (Umgebung.update ref (tupleSet (recordTypes ref) index widened old) c.env)
          rest outerRest c.status c.functions
  | .ite condition yes no =>
      let chosen := if condition.wert c.env then yes else no
      match chosen with
      | .braces block => enterBraced (BFrame.braced [] rfl) block outerRest c.env c.status c.functions
  | .variantMatch value _ =>
      if exprDividesByZero c.env value then some (halt c .ungueltigerWert)
      else some (halt c .ungueltigerWert)
  | .optionMatch value binder _ someBranch noneBranch =>
      match (value.wert c.env : Sum (Wert (indexType _)) PUnit) with
      | .inl payload =>
          match someBranch with
          | .braces block =>
              let binding : Binding := ⟨binder, indexType _, false, false, false⟩
              let extended := Umgebung.erweitere c.env binding payload
              let bs := BBlock.bindings block
              let identity := BBlock.bindings_append block
              some (mk extended
                (BCont.cons (BFrame.block block)
                  (BCont.cons (BFrame.braced bs identity) outerRest)) c.status c.functions)
      | .inr _ =>
          match noneBranch with
          | .braces block => enterBraced (BFrame.braced [] rfl) block outerRest c.env c.status c.functions
  | .whileMeasure condition measure body =>
      if !(condition.wert c.env) then advance c.env rest outerRest c.status c.functions
      else
        let next := measureValue c.env measure
        if next = 0 then some (halt c .abstieg)
        else
          match body with
          | .braces block => enterBraced (BFrame.loop condition measure body next) block outerRest
              c.env c.status c.functions
  | .forRange name _ lo hi _ _ body =>
      let start := (lo.wert c.env).wert
      let stop := (hi.wert c.env).wert
      if start < stop then
        match body with
        | .braces block =>
            let binding := rangeBinding name (min (exprType lo).intLo (exprType hi).intLo)
              (max (exprType lo).intHi (exprType hi).intHi)
            let value := intBindingValue binding start (by
              simp only [binding, rangeBinding, rangeType, Ty.intLo, Ty.intHi]
              rfl) (by omega) (by omega)
            let extended := Umgebung.erweitere c.env binding value
            let bs := BBlock.bindings block
            let identity := BBlock.bindings_append block
            some (mk extended
              (BCont.cons (BFrame.block block)
                (BCont.cons (BFrame.braced bs identity)
                  (BCont.cons (BFrame.forLoop binding stop start body) outerRest)))
              c.status c.functions)
      else advance c.env rest outerRest c.status c.functions
  | .forever label body =>
      match body with
      | .braces block =>
          let mark : BFrame scope scope := BFrame.breakMark label [] rfl
          let bs := BBlock.bindings block
          let identity := BBlock.bindings_append block
          some (mk c.env
            (BCont.cons (BFrame.block block)
              (BCont.cons (BFrame.braced bs identity)
                (BCont.cons (BFrame.foreverLoop body)
                  (BCont.cons mark outerRest)))) c.status c.functions)
  | .callDirect callee =>
      match findFunction c.functions callee.name with
      | none => some (halt c (.ungueltigerRuf callee.name))
      | some fn =>
          match bindArgs c.env callee.args fn.parameters with
          | none => some (halt c (.ungueltigerRuf callee.name))
          | some extended =>
              match fn.body with
              | .braces block =>
                  let bs := BBlock.bindings block
                  let identity := BBlock.bindings_append block
                  let ret : BFrame scope scope := BFrame.callReturn none
                  some (mk extended
                    (BCont.cons (BFrame.block block)
                      (BCont.cons (BFrame.braced bs identity)
                        (BCont.cons ret outerRest))) c.status c.functions)
  | .callIndirect target arguments =>
      let n := (target.wert c.env).wert.toNat
      match c.functions[n]? with
      | none => some (halt c .ungueltigerRuf)
      | some fn =>
          match bindArgs c.env arguments fn.parameters with
          | none => some (halt c .ungueltigerRuf)
          | some extended =>
              match fn.body with
              | .braces block =>
                  let bs := BBlock.bindings block
                  let identity := BBlock.bindings_append block
                  let ret : BFrame scope scope := BFrame.callReturn none
                  some (mk extended
                    (BCont.cons (BFrame.block block)
                      (BCont.cons (BFrame.braced bs identity)
                        (BCont.cons ret outerRest))) c.status c.functions)
  | .returnValue declared value fits =>
      let widened := Wert.widen (exprType value) _ fits (value.wert c.env)
      some (mk c.env (BCont.cons (BFrame.block rest) outerRest) (.done (some ⟨_, widened⟩)) c.functions)
  | .returnVoid _ => some (mk c.env (BCont.cons (BFrame.block rest) outerRest) (.done none) c.functions)
  | .break _ => some (halt c .ueberlauf)
  | .letTuple pattern _ _ value =>
      let slots := tupleNamedSlots pattern (tupleTypes value) (value.wert c.env)
      match prependSlots c.env slots (pattern.bindings (tupleTypes value)) with
      | none => some (halt c .ungueltigerWert)
      | some extended => advance extended rest outerRest c.status c.functions
  | .letOption mutable name _ _ _ initializer =>
      let binding : Binding := ⟨name, indexOptionType _, mutable, false, false⟩
      let value : Wert (indexOptionType _) :=
        match initializer with
        | .absent => .inr PUnit.unit
        | .present expression fits =>
            .inl (Wert.widen (exprType expression) (indexType _) fits (expression.wert c.env))
      advance (Umgebung.erweitere c.env binding value) rest outerRest c.status c.functions

/-- The held reason of a configuration, if any. -/
def reason (c : BaseConfig) : Option Abschluss :=
  match c.status with
  | .held r => some r
  | _ => none

/-- A step holds iff the deterministic step function computes the successor. Since the function is
    deterministic, the relation has at most one successor. -/
def BaseStep (from to : BaseConfig) : Prop := baseStep from = some to

end Gabbro.Core.Base.Impl
