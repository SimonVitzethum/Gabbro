module

public import Core.Sicherheit.Base.Impl.Eval

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-- Construct a configuration from its fields. -/
def mk {scope : Scope} (env : Umgebung scope) (rest : BCont scope) (status : BStatus)
    (functions : List BFunction) : BaseConfig :=
  { env := env, rest := rest, status := status, functions := functions }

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

/-- The payload shapes carried by a variant expression. -/
def variantCasesOf {scope : Scope} {name : List Char} {labels : List Identifier}
    {payloads : List (Option (Ty .value))}
    (_value : Expr scope (variantValueType name labels payloads)) : List (Option (Ty .value)) := payloads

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

/-- Run the variant arm selected by a runtime tag. A wildcard arm covers the remaining tags; a
    payload arm binds the unpacked value into its body scope. -/
def runVariantArms {result : Option (Ty .value)} {scope : Scope} (index : Nat)
    (payload : Option Dynamisch) (env : Umgebung scope) (functions : List BFunction)
    (below : BCont scope) (status : BStatus)
    {labels : List Identifier} {payloads : List (Option (Ty .value))} {allow : Bool}
    (arms : BVariantArms result scope allow labels payloads) : Option BaseConfig :=
  match arms with
  | .done => none
  | .nullary _ _ body rest =>
      if index = 0 then
        match body with
        | .braces block => enterBraced block below env status functions
      else runVariantArms (index - 1) payload env functions below status rest
  | .payload (type := armType) _ binder _ body rest =>
      if index = 0 then
        match payload with
        | some ⟨ty, value⟩ =>
            if h : ty = armType then
              let widened : Wert armType := cast (congrArg Wert h) value
              let binding := payloadBinding binder armType
              let below' := BCont.cons (BFrame.braced [binding] (by rfl)) below
              match body with
              | .braces block =>
                  enterBraced block below' (Umgebung.erweitere env binding widened) status functions
            else none
        | none => none
      else runVariantArms (index - 1) payload env functions below status rest
  | .wildcard body _ _ =>
      match body with
      | .braces block => enterBraced block below env status functions

/-- Enter one iteration of a static range loop. The index is body-local and the re-entry frame
    carries the next value, so the range stays fixed throughout the loop. -/
def enterForIteration {result : Option (Ty .value)} {scope : Scope} (binding : Binding)
    (rlo rhi start stop current : Int) (typeEq : binding.type = .int rlo rhi)
    (startLower : rlo ≤ start) (stopUpper : stop ≤ rhi) (fromStart : start ≤ current)
    (inside : current ≤ stop) (body : BBraced result (binding :: scope))
    (env : Umgebung scope) (outerRest : BCont scope) (functions : List BFunction) :
    Option BaseConfig := by
  have lower : rlo ≤ current := by omega
  have upper : current ≤ rhi := by omega
  let index : Wert binding.type := by
    rw [typeEq]
    exact ⟨current, lower, upper⟩
  let next : BFrame scope scope :=
    .forLoop binding rlo rhi start stop (current + 1) typeEq startLower stopUpper (by omega) body
  let bracedFrame : BFrame scope (binding :: scope) := BFrame.braced [binding] (by rfl)
  cases body with
  | braces block =>
      exact enterBraced block (BCont.cons bracedFrame (BCont.cons next outerRest))
        (Umgebung.erweitere env binding index) .running functions

/-- Search the continuation for the nearest `break` mark with the given label. All frames above
    the mark are discarded; the loop-scope environment captured in the mark is restored. -/
def seekBreak {scope : Scope} (label : Identifier) (functions : List BFunction)
    (cont : BCont scope) : Option BaseConfig :=
  match cont with
  | .nil => none
  | .cons frame outer =>
      match frame with
      | .breakMark found loopEnv =>
          if found.val == label.val then some (mk loopEnv outer .running functions)
          else seekBreak label functions outer
      | _ => seekBreak label functions outer

/-- Unwind a return to the nearest call-return frame, bind the returned value in the caller and
    resume there. With no call frame the value ends the top-level run. -/
def seekReturn {cScope rScope : Scope} (slot : Option Slot) (env : Umgebung cScope)
    (functions : List BFunction) (cont : BCont rScope) : Option BaseConfig :=
  match cont with
  | .nil => some (mk env .nil (.done slot) functions)
  | .cons frame outer =>
      match frame with
      | .callReturnVoid callerEnv callerRest => some (mk callerEnv callerRest .running functions)
      | .callReturnBind callerEnv binding rest outerRest =>
          match slot with
          | some ⟨ty, value⟩ =>
              if h : ty = binding.type then
                let widened : Wert binding.type := cast (congrArg Wert h) value
                advance (Umgebung.erweitere callerEnv binding widened) rest outerRest
                  .running functions
              else some (halt callerEnv .nil functions .ungueltigerWert)
          | none => some (halt callerEnv .nil functions .ungueltigerWert)
      | _ => seekReturn slot env functions outer

/-- Bind call arguments into an empty parameter environment. Argument expressions are evaluated in
    the caller, but the callee sees only its own parameters. -/
def bindParams (slots : List Slot) (parameters : List Binding) : Option (Umgebung parameters) :=
  match parameters, slots with
  | [], [] => some leereUmgebung
  | [], _ :: _ => none
  | _ :: _, [] => none
  | binding :: rest, value :: values => do
      let inner ← bindParams values rest
      if h : binding.type = value.1 then
        some (Umgebung.erweitere inner binding (cast (congrArg Wert h.symm) value.2))
      else none
termination_by parameters.length

def bindArgsFor {scope : Scope} (env : Umgebung scope) (args : List (TypedExpr scope))
    (parameters : List Binding) : Option (Umgebung parameters.reverse) :=
  let slots := (args.map (fun argument => (⟨argument.1, argument.2.wert env⟩ : Slot))).reverse
  bindParams slots parameters.reverse

/-- Enter a named function with arguments bound from the caller. The call-return frame keeps the
    caller environment; `void` discards the result, `bind` installs it at the new local. -/
def enterDirect {result : Option (Ty .value)} {scope : Scope} (fn : BFunction)
    (args : List (TypedExpr scope)) (callerEnv : Umgebung scope)
    (returnFrame : BFrame scope fn.parameters.reverse) (calleeRest : BCont scope)
    (functions : List BFunction) : Option BaseConfig :=
  match bindArgsFor callerEnv args fn.parameters with
  | none => some (halt callerEnv calleeRest functions .ungueltigerWert)
  | some calleeEnv =>
      match fn.body with
      | .braces block => enterBraced block (BCont.cons returnFrame calleeRest)
          calleeEnv .running functions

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
      | .braces block => enterBraced block (restCont rest outerRest) env .running functions
  | .variantMatch value arms =>
      if exprDividesByZero env value then some (halt env (restCont rest outerRest)
        functions .ungueltigerWert)
      else
        let packed : Wert (variantLayout (variantCasesOf value)) := by
          simpa only [variantCasesOf, variantValueType, Wert] using (value.wert env)
        let selected := variantCase (variantCasesOf value) packed
        match runVariantArms selected.1 selected.2 env functions (restCont rest outerRest)
            .running arms with
        | some next => some next
        | none => some (halt env (restCont rest outerRest) functions .ungueltigerWert)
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
  | .forRange name _ lo hi _ _ body =>
      let loTy := exprType lo
      let hiTy := exprType hi
      let a := min (intLo loTy) (intHi hiTy)
      let b := max (intHi hiTy) (intLo loTy)
      let binding : Binding := rangeBinding name a b
      let rlo := a
      let rhi := b
      have hab : a ≤ b := by
        dsimp only [a, b]
        exact le_trans (min_le_right _ _) (le_max_left _ _)
      have typeEq : binding.type = .int rlo rhi := by
        dsimp only [binding, rlo, rhi, rangeBinding, rangeType]
        rw [min_eq_left hab, max_eq_right hab]
      have lower : rlo ≤ (lo.wert env).wert := by
        dsimp only [rlo, a]
        exact le_trans (min_le_left _ _)
          (by simpa only [loTy, exprType, intLo] using (lo.wert env).unten)
      have upper : (hi.wert env).wert ≤ rhi := by
        dsimp only [rhi, b]
        exact le_trans (by simpa only [hiTy, exprType, intHi] using (hi.wert env).oben)
          (le_max_left _ _)
      if inside : (lo.wert env).wert ≤ (hi.wert env).wert then
        enterForIteration binding rlo rhi (lo.wert env).wert (hi.wert env).wert
          (lo.wert env).wert typeEq lower upper (le_refl _) inside body env
          (restCont rest outerRest) functions
      else advance env rest outerRest .running functions
  | .forever label body =>
      match body with
      | .braces block =>
          let below :=
            match label with
            | some l => BCont.cons (BFrame.foreverLoop body)
                (BCont.cons (BFrame.breakMark l env) (restCont rest outerRest))
            | none => BCont.cons (BFrame.foreverLoop body) (restCont rest outerRest)
          enterBraced block below env .running functions
  | .callDirect callee =>
      match findFunction functions callee.name with
      | none => some (halt env (restCont rest outerRest) functions (.ungueltigerRuf callee.name))
      | some fn =>
          let frame : BFrame before fn.parameters.reverse :=
            .callReturnVoid env (restCont rest outerRest)
          enterDirect (result := result) fn callee.args env frame (restCont rest outerRest) functions
  | .callIndirect target args =>
      let n := (target.wert env).wert.toNat
      match functions[n]? with
      | none => some (halt env (restCont rest outerRest) functions .ungueltigerWert)
      | some fn =>
          let frame : BFrame before fn.parameters.reverse :=
            .callReturnVoid env (restCont rest outerRest)
          enterDirect (result := result) fn args env frame (restCont rest outerRest) functions
  | .returnValue _ value fits =>
      let widened := Wert.widen (exprType value) _ fits (value.wert env)
      seekReturn (some ⟨_, widened⟩) env functions (restCont rest outerRest)
  | .returnVoid _ => seekReturn none env functions (restCont rest outerRest)
  | .break label =>
      match seekBreak label functions (restCont rest outerRest) with
      | some next => some next
      | none => some (halt env (restCont rest outerRest) functions (.ueberlauf (some label)))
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
  | .bindCall name _ written _ call =>
      match findFunction functions call.name with
      | none => some (mk env .nil (.held (.ungueltigerRuf call.name)) functions)
      | some fn =>
          match bindArgsFor env call.args fn.parameters with
          | none => some (mk env .nil (.held .ungueltigerWert) functions)
          | some calleeEnv =>
              let binding := written.binding name false false
              let frame : BFrame (binding :: before) fn.parameters.reverse :=
                .callReturnBind env binding rest outerRest
              match fn.body with
              | .braces block =>
                  enterBraced block (BCont.cons frame (restCont rest outerRest))
                    calleeEnv .running functions
  | .returnOption declared initializer =>
      let count := initializerCount initializer
      let value : Wert (indexOptionType count) :=
        match initializer with
        | .absent => optionAbsent
        | .present expression fits =>
            optionPresent (Wert.widen (exprType expression) (indexType _) fits (expression.wert env))
      seekReturn (some ⟨indexOptionType count, value⟩) env functions (restCont rest outerRest)
  | .narrowElse source _ _ lower upper _ failure =>
      let current := env source
      if inside : lower ≤ current.wert ∧ current.wert ≤ upper then
        let binding := narrowBinding source lower upper
        let snapshot : Wert binding.type := by
          dsimp only [binding, narrowBinding]
          exact ⟨current.wert, max_le current.unten inside.1, le_min current.oben inside.2⟩
        advance (Umgebung.erweitere env binding snapshot) rest outerRest .running functions
      else
        match failure with
        | .void _ => seekReturn none env functions (restCont rest outerRest)
        | .value _ value fits =>
            let widened := Wert.widen (exprType value) _ fits (value.wert env)
            seekReturn (some ⟨_, widened⟩) env functions (restCont rest outerRest)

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
  | .forLoop binding rlo rhi start stop current typeEq startLower stopUpper fromStart body =>
      if done : stop < current then some (mk env outerRest .running functions)
      else
        enterForIteration binding rlo rhi start stop current typeEq startLower stopUpper
          fromStart (by omega) body env outerRest functions
  | .foreverLoop body =>
      match body with
      | .braces block => enterBraced block (BCont.cons (BFrame.foreverLoop body) outerRest)
          env .running functions
  | .breakMark .. => none
  | .callReturnVoid callerEnv callerRest => some (mk callerEnv callerRest .running functions)
  | .callReturnBind callerEnv _ _ _ => some (halt callerEnv .nil functions .ungueltigerWert)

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
