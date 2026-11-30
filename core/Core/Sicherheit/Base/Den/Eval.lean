module

public import Core.Sicherheit.Base.Den.Outcome

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- The selected tag and payload of a variant expression. This is pure expression evaluation; it
    mentions no configuration and no step. -/
def denVariantSelection {scope : Scope} {name : List Char} {labels : List Identifier}
    {payloads : List (Option (Ty .value))} (env : Umgebung scope)
    (value : Expr scope (variantValueType name labels payloads)) : Nat × Option DenValue :=
  let packed : Wert (variantLayout (variantCasesOf value)) := by
    simpa only [variantCasesOf, variantValueType, Wert] using (value.wert env)
  variantCase (variantCasesOf value) packed

/-- The fixed data of a range loop: its body binding, its index type bounds, its endpoints and the
    proofs that keep the running index inside that type. -/
structure RangeBounds where
  binding : Binding
  rlo : Int
  rhi : Int
  start : Int
  stop : Int
  typeEq : binding.type = .int rlo rhi
  startLower : rlo ≤ start
  stopUpper : stop ≤ rhi

/-- Compute the range data of one loop entry from its endpoint expressions. -/
def denRangeBounds (name : Identifier) {scope : Scope} (env : Umgebung scope)
    (lo : Expr scope (.int low lowHi)) (hi : Expr scope (.int highLo high)) : RangeBounds :=
  let loTy := exprType lo
  let hiTy := exprType hi
  let a := min (intLo loTy) (intHi hiTy)
  let b := max (intHi hiTy) (intLo loTy)
  have hab : a ≤ b := by
    dsimp only [a, b]
    exact le_trans (min_le_right _ _) (le_max_left _ _)
  { binding := rangeBinding name a b
    rlo := a
    rhi := b
    start := (lo.wert env).wert
    stop := (hi.wert env).wert
    typeEq := by
      dsimp only [rangeBinding, rangeType]
      rw [min_eq_left hab, max_eq_right hab]
    startLower := by
      dsimp only [a]
      exact le_trans (min_le_left _ _) (by simpa only [loTy, exprType, intLo] using (lo.wert env).unten)
    stopUpper := by
      dsimp only [b]
      exact le_trans (by simpa only [hiTy, exprType, intHi] using (hi.wert env).oben) (le_max_left _ _) }

/-- Whether an abrupt outcome is a break matching the label of an enclosing unbounded loop. -/
def denBreakMatches (label : Option Identifier) {result : Option (Ty .value)} {scope : Scope} :
    Outcome result scope → Bool
  | .broke found _ => match label with
      | some written => found.val == written.val
      | none => false
  | _ => false

/-- The value of a void call result: a callee that returns a value discards it and resumes the
    caller, an abrupt result unwinds through the call. -/
inductive VoidCallResult {calleeResult callerResult : Option (Ty .value)} {scope callee : Scope}
    (callerEnv : Umgebung scope) : Outcome calleeResult callee → Outcome callerResult scope → Prop where
  | normal (envCallee : Umgebung callee) : VoidCallResult callerEnv (.normal envCallee) (.normal callerEnv)
  | returned (value : Option DenValue) : VoidCallResult callerEnv (.returned value) (.normal callerEnv)
  | broke (label : Identifier) (pack : EnvPack) : VoidCallResult callerEnv (.broke label pack) (.broke label pack)
  | error (kind : Abschluss) : VoidCallResult callerEnv (.error kind) (.error kind)

/-- The value of a binding call: a fitting returned value is installed in the caller, a missing or
    ill-typed value is an error, and an abrupt result unwinds through the call. A callee that falls
    off its end without returning is an error here; every checked function returns on every path. -/
inductive BindCallResult {calleeResult callerResult : Option (Ty .value)} {scope callee : Scope}
    (callerEnv : Umgebung scope) (binding : Binding) :
    Outcome calleeResult callee → Outcome callerResult (binding :: scope) → Prop where
  | returned (value : DenValue) (eq : value.1 = binding.type) :
      BindCallResult callerEnv binding (.returned (some value))
        (.normal (Umgebung.erweitere callerEnv binding (cast (congrArg Wert eq) value.2)))
  | returnedNone : BindCallResult callerEnv binding (.returned none) (.error .ungueltigerWert)
  | returnedWrong (value : DenValue) (eq : value.1 ≠ binding.type) :
      BindCallResult callerEnv binding (.returned (some value)) (.error .ungueltigerWert)
  | fellThrough (envCallee : Umgebung callee) :
      BindCallResult callerEnv binding (.normal envCallee) (.error .ungueltigerWert)
  | broke (label : Identifier) (pack : EnvPack) :
      BindCallResult callerEnv binding (.broke label pack) (.broke label pack)
  | error (kind : Abschluss) : BindCallResult callerEnv binding (.error kind) (.error kind)

mutual

/-- Big-step evaluation of one base statement. The relation is structural over the statement tree:
    no program counter, no continuation frame and no reference to `baseStep` occur in its definition.
    An error is an ordinary outcome, so every rule is total in the operand. -/
inductive EvalStmt (functions : List BFunction) :
    {result : Option (Ty .value)} → {before after : Scope} → BStmt result before after → Umgebung before → Outcome result after → Prop where
  | empty {result : Option (Ty .value)} {before after : Scope} (env : Umgebung before) :
      EvalStmt functions (.empty : BStmt result before before) env (.normal env)
  | seqNormal {result : Option (Ty .value)} {before after : Scope} {middle : Scope} (first : BStmt result before middle) (second : BStmt result middle after)
      (env : Umgebung before) (envMiddle : Umgebung middle) (outcome : Outcome result after)
      (headEval : EvalStmt functions first env (.normal envMiddle))
      (tailEval : EvalStmt functions second envMiddle outcome) :
      EvalStmt functions (.seq first second) env outcome
  | seqAbrupt {result : Option (Ty .value)} {before after : Scope} {middle : Scope} (first : BStmt result before middle) (second : BStmt result middle after)
      (env : Umgebung before) (abrupt : Outcome result middle) (outcome : Outcome result after)
      (headEval : EvalStmt functions first env abrupt) (prop : Outcome.propagate abrupt outcome) :
      EvalStmt functions (.seq first second) env outcome
  | core {result : Option (Ty .value)} {before after : Scope} (form : BCore result before after) (env : Umgebung before) (outcome : Outcome result after)
      (eval : EvalCore functions form env outcome) :
      EvalStmt functions (.core form) env outcome
  | memory {result : Option (Ty .value)} {before after : Scope} (form : BMemory result before after) (env : Umgebung before) :
      EvalStmt functions (.memory form) env (.error .ungueltigerWert)
  | concurrency {result : Option (Ty .value)} {before after : Scope} (form : BConcurrency result before after) (env : Umgebung before) :
      EvalStmt functions (.concurrency form) env (.error .ungueltigerWert)
  | external {result : Option (Ty .value)} {before after : Scope} (form : BExternal result before after) (env : Umgebung before) :
      EvalStmt functions (.external form) env (.error .ungueltigerWert)
  | security {result : Option (Ty .value)} {before after : Scope} (form : BSecurity result before after) (env : Umgebung before) :
      EvalStmt functions (.security form) env (.error .ungueltigerWert)

/-- Big-step evaluation of a block: the normal environment of the head becomes the input of the
    rest; an abrupt head skips the rest. -/
inductive EvalBlock (functions : List BFunction) :
    {result : Option (Ty .value)} → {before after : Scope} → BBlock result before after → Umgebung before → Outcome result after → Prop where
  | done {result : Option (Ty .value)} {before after : Scope} (env : Umgebung before) :
      EvalBlock functions (.done : BBlock result before before) env (.normal env)
  | stepNormal {result : Option (Ty .value)} {before after : Scope} {middle : Scope} (first : BStmt result before middle) (rest : BBlock result middle after)
      (env : Umgebung before) (envMiddle : Umgebung middle) (outcome : Outcome result after)
      (headEval : EvalStmt functions first env (.normal envMiddle))
      (tailEval : EvalBlock functions rest envMiddle outcome) :
      EvalBlock functions (.step first rest) env outcome
  | stepAbrupt {result : Option (Ty .value)} {before after : Scope} {middle : Scope} (first : BStmt result before middle) (rest : BBlock result middle after)
      (env : Umgebung before) (abrupt : Outcome result middle) (outcome : Outcome result after)
      (headEval : EvalStmt functions first env abrupt) (prop : Outcome.propagate abrupt outcome) :
      EvalBlock functions (.step first rest) env outcome

/-- A braced body evaluates its block and then shrinks the normal environment across its binder
    prefix, which is exactly the scope exit of the structured body. -/
inductive EvalBraced (functions : List BFunction) :
    {result : Option (Ty .value)} → {before after : Scope} → BBraced result before → Umgebung before → Outcome result after → Prop where
  | braces {result : Option (Ty .value)} {before after : Scope} {afterInner : Scope} (block : BBlock result before afterInner) (env : Umgebung before)
      (inner : Outcome result afterInner) (outcome : Outcome result before) (eq : after = before)
      (eval : EvalBlock functions block env inner)
      (identity : outcome = Outcome.shrink (BBlock.bindings block) (BBlock.bindings_append block) inner) :
      EvalBraced functions (.braces block) env (eq.symm ▸ outcome)

/-- Big-step evaluation of one core form. Loops recurse on the same form with a smaller measure or
    the next range index; calls evaluate the callee body as a nested big-step evaluation. -/
inductive EvalCore (functions : List BFunction) :
    {result : Option (Ty .value)} → {before after : Scope} → BCore result before after → Umgebung before → Outcome result after → Prop where
  | letImmutable {result : Option (Ty .value)} {before after : Scope} (name : Identifier) (ordinary : name.val ≠ "mut".toList) (value : Expr before ty)
      (env : Umgebung before) :
      EvalCore functions (.letImmutable name ordinary value) env
        (.normal (Umgebung.erweitere env ⟨name, exprType value, false, false, false⟩ (value.wert env)))
  | letMutable {result : Option (Ty .value)} {before after : Scope} (name : Identifier) (ordinary : ordinaryLocal name) (written : WrittenType)
      (valid : written.valid before) (value : Expr before ty) (fits : Fits ty written.type)
      (env : Umgebung before) :
      EvalCore functions (.letMutable name ordinary written valid value fits) env
        (.normal (Umgebung.erweitere env (written.binding name true false)
          (Wert.widen (exprType value) written.type fits (value.wert env))))
  | letMutableValue {result : Option (Ty .value)} {before after : Scope} (name : Identifier) (ordinary : ordinaryLocal name) (value : Expr before ty)
      (env : Umgebung before) :
      EvalCore functions (.letMutableValue name ordinary value) env
        (.normal (Umgebung.erweitere env ⟨name, exprType value, true, false, false⟩ (value.wert env)))
  | assign {result : Option (Ty .value)} {before after : Scope} (ref : Local before (.int lo hi)) (visible : ref.visible) (writable : ref.binding.mutable = true)
      (value : Expr before (.int valueLo valueHi)) (fits : Fits (.int valueLo valueHi) (.int lo hi))
      (env : Umgebung before) :
      EvalCore functions (.assign ref visible writable value fits) env
        (if exprDividesByZero env value then .error .ungueltigerWert
         else .normal (Umgebung.update ref (Wert.widen (exprType value) (.int lo hi) fits (value.wert env)) env))
  | assignField {result : Option (Ty .value)} {before after : Scope} (ref : Local before (recordValueType name labels types)) (visible : ref.visible)
      (writable : ref.binding.mutable = true) (field : Identifier) (index : Fin types.length)
      (written : RecordFieldAt labels field index.val) (value : Expr before source)
      (fits : Fits source (types.get index)) (env : Umgebung before) :
      EvalCore functions (.assignField ref visible writable field index written value fits) env
        (if exprDividesByZero env value then .error .ungueltigerWert
         else .normal (Umgebung.update ref
           (let old : Wert (recordValueType name labels types) := env ref;
             tupleSet types index (Wert.widen (exprType value) (types.get index) fits (value.wert env)) old) env))
  | iteTrue {result : Option (Ty .value)} {before after : Scope} (condition : Expr before .bool) (yes no : BBraced result before)
      (env : Umgebung before) (outcome : Outcome result before) (holds : exprBool env condition = true)
      (eval : EvalBraced functions yes env outcome) :
      EvalCore functions (.ite condition yes no) env outcome
  | iteFalse {result : Option (Ty .value)} {before after : Scope} (condition : Expr before .bool) (yes no : BBraced result before)
      (env : Umgebung before) (outcome : Outcome result before) (holds : exprBool env condition = false)
      (eval : EvalBraced functions no env outcome) :
      EvalCore functions (.ite condition yes no) env outcome
  | variantZero {result : Option (Ty .value)} {before after : Scope} (value : Expr before (variantValueType name labels payloads))
      (arms : BVariantArms result before false labels payloads) (env : Umgebung before)
      (zero : exprDividesByZero env value = true) :
      EvalCore functions (.variantMatch value arms) env (.error .ungueltigerWert)
  | variantOk {result : Option (Ty .value)} {before after : Scope} (value : Expr before (variantValueType name labels payloads))
      (arms : BVariantArms result before false labels payloads) (env : Umgebung before)
      (outcome : Outcome result before) (safe : exprDividesByZero env value = false)
      (eval : EvalArms functions (denVariantSelection env value).1 (denVariantSelection env value).2
        arms env outcome) :
      EvalCore functions (.variantMatch value arms) env outcome
  | optionSome {result : Option (Ty .value)} {before after : Scope} (value : Expr before (indexOptionType count)) (binder : Identifier)
      (ordinary : ordinaryLocal binder) (someBranch : BBraced result (⟨binder, indexType count, false, false, false⟩ :: before))
      (noneBranch : BBraced result before) (env : Umgebung before) (payload : Wert (indexType count))
      (selected : optionPayload (value.wert env) = some payload) (outcome : Outcome result before)
      (inner : Outcome result (⟨binder, indexType count, false, false, false⟩ :: before))
      (evalBody : EvalBraced functions someBranch
        (Umgebung.erweitere env ⟨binder, indexType count, false, false, false⟩ payload) inner)
      (shrink : outcome = Outcome.shrink [⟨binder, indexType count, false, false, false⟩] rfl inner) :
      EvalCore functions (.optionMatch value binder ordinary someBranch noneBranch) env outcome
  | optionNone {result : Option (Ty .value)} {before after : Scope} (value : Expr before (indexOptionType count)) (binder : Identifier)
      (ordinary : ordinaryLocal binder) (someBranch : BBraced result (⟨binder, indexType count, false, false, false⟩ :: before))
      (noneBranch : BBraced result before) (env : Umgebung before) (outcome : Outcome result before)
      (selected : optionPayload (value.wert env) = none)
      (eval : EvalBraced functions noneBranch env outcome) :
      EvalCore functions (.optionMatch value binder ordinary someBranch noneBranch) env outcome
  | whileFalse {result : Option (Ty .value)} {before after : Scope} (condition : Expr before .bool) (measure : Measure before) (body : BBraced result before)
      (env : Umgebung before) (holds : exprBool env condition = false) :
      EvalCore functions (.whileMeasure condition measure body) env (.normal env)
  | whileNormal {result : Option (Ty .value)} {before after : Scope} (condition : Expr before .bool) (measure : Measure before) (body : BBraced result before)
      (env : Umgebung before) (envBody : Umgebung before) (outcome : Outcome result before)
      (holds : exprBool env condition = true)
      (evalBody : EvalBraced functions body env (.normal envBody))
      (descent : measureValue envBody measure < measureValue env measure)
      (loop : EvalCore functions (.whileMeasure condition measure body) envBody outcome) :
      EvalCore functions (.whileMeasure condition measure body) env outcome
  | whileBadMeasure {result : Option (Ty .value)} {before after : Scope} (condition : Expr before .bool) (measure : Measure before) (body : BBraced result before)
      (env : Umgebung before) (envBody : Umgebung before)
      (holds : exprBool env condition = true)
      (evalBody : EvalBraced functions body env (.normal envBody))
      (bad : ¬ measureValue envBody measure < measureValue env measure) :
      EvalCore functions (.whileMeasure condition measure body) env (.error .ungueltigerWert)
  | whileAbrupt {result : Option (Ty .value)} {before after : Scope} (condition : Expr before .bool) (measure : Measure before) (body : BBraced result before)
      (env : Umgebung before) (abrupt : Outcome result before) (outcome : Outcome result before)
      (holds : exprBool env condition = true)
      (evalBody : EvalBraced functions body env abrupt)
      (prop : Outcome.propagate abrupt outcome) :
      EvalCore functions (.whileMeasure condition measure body) env outcome
  | forRange {result : Option (Ty .value)} {before after : Scope} (name : Identifier) (ordinary : ordinaryLocal name)
      (lo : Expr before (.int low lowHi)) (hi : Expr before (.int highLo high))
      (staticLo : lo.static) (staticHi : hi.static) (env : Umgebung before)
      (body : BBraced result ((denRangeBounds name env lo hi).binding :: before))
      (outcome : Outcome result before)
      (eval : EvalRangeFrom functions name (denRangeBounds name env lo hi) (lo.wert env).wert
        (le_refl _) body env outcome) :
      EvalCore functions (.forRange name ordinary lo hi staticLo staticHi body) env outcome
  | foreverAbrupt {result : Option (Ty .value)} {before after : Scope} (label : Option Identifier) (body : BBraced result before)
      (env : Umgebung before) (abrupt : Outcome result before) (outcome : Outcome result before)
      (evalBody : EvalBraced functions body env abrupt) (prop : Outcome.propagate abrupt outcome)
      (unmatched : denBreakMatches label abrupt = false) :
      EvalCore functions (.forever label body) env outcome
  | foreverBreak {result : Option (Ty .value)} {before after : Scope} (label : Identifier) (body : BBraced result before)
      (env : Umgebung before) (pack : EnvPack)
      (evalBody : EvalBraced functions body env ((.broke label pack) : Outcome result before)) :
      EvalCore functions (.forever (some label) body) env (.normal env)
  | foreverNormal {result : Option (Ty .value)} {before after : Scope} (label : Option Identifier) (body : BBraced result before)
      (env : Umgebung before) (envBody : Umgebung before) (outcome : Outcome result before)
      (evalBody : EvalBraced functions body env (.normal envBody))
      (loop : EvalCore functions (.forever label body) envBody outcome) :
      EvalCore functions (.forever label body) env outcome
  | callMissing {result : Option (Ty .value)} {before after : Scope} (callee : DirectCall before) (env : Umgebung before)
      (missing : findFunction functions callee.name = none) :
      EvalCore functions (.callDirect callee) env (.error (.ungueltigerRuf callee.name))
  | callBindFail {result : Option (Ty .value)} {before after : Scope} (callee : DirectCall before) (env : Umgebung before) (fn : BFunction)
      (found : findFunction functions callee.name = some fn)
      (failed : bindArgsFor env callee.args fn.parameters = none) :
      EvalCore functions (.callDirect callee) env (.error .ungueltigerWert)
  | callOk {result : Option (Ty .value)} {before after : Scope} (callee : DirectCall before) (env : Umgebung before) (fn : BFunction)
      (calleeEnv : Umgebung fn.parameters.reverse) (outcome : Outcome result before)
      (found : findFunction functions callee.name = some fn)
      (bound : bindArgsFor env callee.args fn.parameters = (some calleeEnv : Option (Umgebung fn.parameters.reverse)))
      (resultEq : fn.result = result)
      (inner : Outcome fn.result fn.parameters.reverse)
      (evalBody : EvalBraced functions (resultEq ▸ fn.body) calleeEnv (resultEq ▸ inner))
      (finish : VoidCallResult env inner outcome) :
      EvalCore functions (.callDirect callee) env outcome
  | indirectMissing {result : Option (Ty .value)} {before after : Scope} (target : Expr before (.int lo hi)) (args : List (TypedExpr before)) (env : Umgebung before)
      (missing : functions[(target.wert env).wert.toNat]? = none) :
      EvalCore functions (.callIndirect target args) env (.error .ungueltigerWert)
  | indirectBindFail {result : Option (Ty .value)} {before after : Scope} (target : Expr before (.int lo hi)) (args : List (TypedExpr before)) (env : Umgebung before)
      (fn : BFunction) (present : functions[(target.wert env).wert.toNat]? = some fn)
      (failed : bindArgsFor env args fn.parameters = none) :
      EvalCore functions (.callIndirect target args) env (.error .ungueltigerWert)
  | indirectOk {result : Option (Ty .value)} {before after : Scope} (target : Expr before (.int lo hi)) (args : List (TypedExpr before)) (env : Umgebung before)
      (fn : BFunction) (calleeEnv : Umgebung fn.parameters.reverse) (outcome : Outcome result before)
      (present : functions[(target.wert env).wert.toNat]? = some fn)
      (bound : bindArgsFor env args fn.parameters = (some calleeEnv : Option (Umgebung fn.parameters.reverse)))
      (resultEq : fn.result = result)
      (inner : Outcome fn.result fn.parameters.reverse)
      (evalBody : EvalBraced functions (resultEq ▸ fn.body) calleeEnv (resultEq ▸ inner))
      (finish : VoidCallResult env inner outcome) :
      EvalCore functions (.callIndirect target args) env outcome
  | returnValueError {result : Option (Ty .value)} {before after : Scope} (declared : result = some expected) (value : Expr before ty) (fits : Fits ty expected)
      (env : Umgebung before) (zero : exprDividesByZero env value = true) :
      EvalCore functions (.returnValue declared value fits) env (.error .ungueltigerWert)
  | returnValueOk {result : Option (Ty .value)} {before after : Scope} (declared : result = some expected) (value : Expr before ty) (fits : Fits ty expected)
      (env : Umgebung before) (safe : exprDividesByZero env value = false) :
      EvalCore functions (.returnValue declared value fits) env
        (.returned (some ⟨expected, Wert.widen (exprType value) expected fits (value.wert env)⟩))
  | returnVoid {result : Option (Ty .value)} {before after : Scope} (declared : result = none) (env : Umgebung before) :
      EvalCore functions (.returnVoid declared) env (.returned none)
  | break {result : Option (Ty .value)} {before after : Scope} (label : Identifier) (env : Umgebung before) :
      EvalCore functions (.break label : BCore result before before) env (.broke label ⟨env⟩)
  | letTuple {result : Option (Ty .value)} {before after : Scope} (pattern : TuplePattern) (annotation : Option WrittenType)
      (checked : pattern.valid before annotation (first :: second :: types))
      (value : Expr before (tupleType (first :: second :: types))) (env : Umgebung before) :
      EvalCore functions (.letTuple pattern annotation checked value) env
        (match prependSlots env (tupleNamedSlots pattern (tupleTypes value) (value.wert env))
            (pattern.bindings (tupleTypes value)) with
         | none => .error .ungueltigerWert
         | some extended => .normal extended)
  | letOption {result : Option (Ty .value)} {before after : Scope} (mutable : Bool) (name : Identifier) (ordinary : ordinaryLocal name)
      (carrier : Identifier) (resolved : before.carrierCount carrier = some count)
      (initializer : OptionInitializer before count) (env : Umgebung before) :
      EvalCore functions (.letOption mutable name ordinary carrier resolved initializer) env
        (.normal (Umgebung.erweitere env ⟨name, indexOptionType count, mutable, false, false⟩
          (match initializer with
           | .absent => optionAbsent
           | .present expression fits =>
               optionPresent (Wert.widen (exprType expression) (indexType _) fits (expression.wert env)))))
  | bindMissing {result : Option (Ty .value)} {before after : Scope} (name : Identifier) (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name)
      (written : WrittenType) (valid : written.valid before) (call : DirectCall before) (env : Umgebung before)
      (missing : findFunction functions call.name = none) :
      EvalCore functions (.bindCall name ordinary written valid call) env
        (.error (.ungueltigerRuf call.name))
  | bindFail {result : Option (Ty .value)} {before after : Scope} (name : Identifier) (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name)
      (written : WrittenType) (valid : written.valid before) (call : DirectCall before) (env : Umgebung before)
      (fn : BFunction) (found : findFunction functions call.name = some fn)
      (failed : bindArgsFor env call.args fn.parameters = none) :
      EvalCore functions (.bindCall name ordinary written valid call) env (.error .ungueltigerWert)
  | bindOk {result : Option (Ty .value)} {before after : Scope} (name : Identifier) (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name)
      (written : WrittenType) (valid : written.valid before) (call : DirectCall before) (env : Umgebung before)
      (fn : BFunction) (calleeEnv : Umgebung fn.parameters.reverse) (outcome : Outcome result (written.binding name false false :: before))
      (found : findFunction functions call.name = some fn)
      (bound : bindArgsFor env call.args fn.parameters = (some calleeEnv : Option (Umgebung fn.parameters.reverse)))
      (resultEq : fn.result = result)
      (inner : Outcome fn.result fn.parameters.reverse)
      (evalBody : EvalBraced functions (resultEq ▸ fn.body) calleeEnv (resultEq ▸ inner))
      (finish : BindCallResult env (written.binding name false false) inner outcome) :
      EvalCore functions (.bindCall name ordinary written valid call) env outcome
  | returnOption {result : Option (Ty .value)} {before after : Scope} (declared : result = some (indexOptionType count))
      (initializer : OptionInitializer before count) (env : Umgebung before) :
      EvalCore functions (.returnOption declared initializer) env
        (.returned (some ⟨indexOptionType count,
          match initializer with
          | .absent => optionAbsent
          | .present expression fits =>
              optionPresent (Wert.widen (exprType expression) (indexType _) fits (expression.wert env))⟩))
  | narrowOk {result : Option (Ty .value)} {before after : Scope} (source : Local before (.int lo hi)) (visible : source.visible)
      (publicSource : source.binding.secret = false) (lower upper : Int) (ordered : lower ≤ upper)
      (failure : NarrowFailure result before) (env : Umgebung before)
      (inside : lower ≤ (env source).wert ∧ (env source).wert ≤ upper) :
      EvalCore functions (.narrowElse source visible publicSource lower upper ordered failure) env
        (.normal (Umgebung.erweitere env (narrowBinding source lower upper) (by
          dsimp only [narrowBinding]
          exact ⟨(env source).wert, max_le (env source).unten inside.1, le_min (env source).oben inside.2⟩)))
  | narrowFailVoid {result : Option (Ty .value)} {before after : Scope} (source : Local before (.int lo hi)) (visible : source.visible)
      (publicSource : source.binding.secret = false) (lower upper : Int) (ordered : lower ≤ upper)
      (declared : result = none) (env : Umgebung before)
      (outside : ¬ (lower ≤ (env source).wert ∧ (env source).wert ≤ upper)) :
      EvalCore functions (.narrowElse source visible publicSource lower upper ordered (.void declared)) env
        (.returned none)
  | narrowFailValueZero {result : Option (Ty .value)} {before after : Scope} (source : Local before (.int lo hi)) (visible : source.visible)
      (publicSource : source.binding.secret = false) (lower upper : Int) (ordered : lower ≤ upper)
      (declared : result = some expected) (value : Expr before ty) (fits : Fits ty expected)
      (env : Umgebung before)
      (outside : ¬ (lower ≤ (env source).wert ∧ (env source).wert ≤ upper))
      (zero : exprDividesByZero env value = true) :
      EvalCore functions (.narrowElse source visible publicSource lower upper ordered (.value declared value fits)) env
        (.error .ungueltigerWert)
  | narrowFailValueOk {result : Option (Ty .value)} {before after : Scope} (source : Local before (.int lo hi)) (visible : source.visible)
      (publicSource : source.binding.secret = false) (lower upper : Int) (ordered : lower ≤ upper)
      (declared : result = some expected) (value : Expr before ty) (fits : Fits ty expected)
      (env : Umgebung before)
      (outside : ¬ (lower ≤ (env source).wert ∧ (env source).wert ≤ upper))
      (safe : exprDividesByZero env value = false) :
      EvalCore functions (.narrowElse source visible publicSource lower upper ordered (.value declared value fits)) env
        (.returned (some ⟨expected, Wert.widen (exprType value) expected fits (value.wert env)⟩))

/-- Select one variant arm. The index descends through the arms until the selected tag; a payload
    arm extends the environment with its unpacked value and shrinks back on exit. -/
inductive EvalArms (functions : List BFunction) :
    {result : Option (Ty .value)} → {before after : Scope} → Nat → Option DenValue → {allow : Bool} → {labels : List Identifier} →
    {payloads : List (Option (Ty .value))} → BVariantArms result before allow labels payloads →
    Umgebung before → Outcome result after → Prop where
  | exhausted {result : Option (Ty .value)} {before after : Scope} {allow : Bool} {labels : List Identifier} {payloads : List (Option (Ty .value))}  (index : Nat) (payload : Option DenValue) (env : Umgebung before) (eq : after = before) :
      EvalArms functions index payload (.done : BVariantArms result before allow [] []) env
        (eq.symm ▸ (.error .ungueltigerWert : Outcome result before))
  | nullaryHere {result : Option (Ty .value)} {before after : Scope} {allow : Bool} {labels : List Identifier} {payloads : List (Option (Ty .value))}  (label : Identifier) (caseName : label.val ≠ ['_']) (body : BBraced result before)
      (rest : BVariantArms result before true labels payloads) (env : Umgebung before)
      (outcome : Outcome result before) (eq : after = before) (here : index = 0)
      (eval : EvalBraced functions body env outcome) :
      EvalArms functions index payload (.nullary label caseName body rest) env (eq.symm ▸ outcome)
  | nullaryLater {result : Option (Ty .value)} {before after : Scope} {allow : Bool} {labels : List Identifier} {payloads : List (Option (Ty .value))}  (label : Identifier) (caseName : label.val ≠ ['_']) (body : BBraced result before)
      (rest : BVariantArms result before true labels payloads) (env : Umgebung before)
      (outcome : Outcome result before) (eq : after = before) (later : index ≠ 0)
      (eval : EvalArms functions (index - 1) payload rest env outcome) :
      EvalArms functions index payload (.nullary label caseName body rest) env (eq.symm ▸ outcome)
  | payloadHere {result : Option (Ty .value)} {before after : Scope} {allow : Bool} {labels : List Identifier} {payloads : List (Option (Ty .value))}  (label binder : Identifier) (ordinary : ordinaryLocal binder)
      (body : BBraced result (payloadBinding binder armType :: before))
      (rest : BVariantArms result before true labels payloads) (env : Umgebung before)
      (value : DenValue) (outcome : Outcome result before) (eq : after = before) (here : index = 0)
      (selected : payload = some value) (typeEq : value.1 = armType)
      (inner : Outcome result (payloadBinding binder armType :: before))
      (evalBody : EvalBraced functions body
        (Umgebung.erweitere env (payloadBinding binder armType) (cast (congrArg Wert typeEq) value.2)) inner)
      (shrink : outcome = Outcome.shrink [payloadBinding binder armType] rfl inner) :
      EvalArms functions index payload (.payload label binder ordinary body rest) env (eq.symm ▸ outcome)
  | payloadLater {result : Option (Ty .value)} {before after : Scope} {allow : Bool} {labels : List Identifier} {payloads : List (Option (Ty .value))}  (label binder : Identifier) (ordinary : ordinaryLocal binder)
      (body : BBraced result (payloadBinding binder armType :: before))
      (rest : BVariantArms result before true labels payloads) (env : Umgebung before)
      (outcome : Outcome result before) (eq : after = before) (later : index ≠ 0)
      (eval : EvalArms functions (index - 1) payload rest env outcome) :
      EvalArms functions index payload (.payload label binder ordinary body rest) env (eq.symm ▸ outcome)
  | wildcard {result : Option (Ty .value)} {before after : Scope} {allow : Bool} {labels : List Identifier} {payloads : List (Option (Ty .value))}  (body : BBraced result before) (nonempty : labels ≠ [])
      (shape : labels.length = payloads.length) (env : Umgebung before)
      (outcome : Outcome result before) (eq : after = before) (eval : EvalBraced functions body env outcome) :
      EvalArms functions index payload (.wildcard body nonempty shape) env (eq.symm ▸ outcome)

/-- Iterate a range loop from the current index. When the body completes normally the next index is
    evaluated in the environment the body left behind; an abrupt body skips the remaining indices. -/
inductive EvalRangeFrom (functions : List BFunction) :
    {result : Option (Ty .value)} → {before after : Scope} → (name : Identifier) → (bounds : RangeBounds) → (current : Int) → bounds.start ≤ current →
    BBraced result (bounds.binding :: before) → Umgebung before → Outcome result after → Prop where
  | done {result : Option (Ty .value)} {before after : Scope} (name : Identifier) (bounds : RangeBounds)
      (current : Int) (fromStart : bounds.start ≤ current)
      (body : BBraced result (bounds.binding :: before)) (env : Umgebung before) (eq : after = before)
      (past : bounds.stop < current) :
      EvalRangeFrom functions name bounds current fromStart body env (eq.symm ▸ (.normal env : Outcome result before))
  | stepNormal {result : Option (Ty .value)} {before after : Scope} (name : Identifier) (bounds : RangeBounds)
      (current : Int) (fromStart : bounds.start ≤ current)
      (body : BBraced result (bounds.binding :: before)) (env : Umgebung before)
      (outcome : Outcome result before) (eq : after = before)
      (inside : current ≤ bounds.stop)
      (lower : bounds.rlo ≤ current) (upper : current ≤ bounds.rhi)
      (inner : Outcome result (bounds.binding :: before))
      (index : Wert bounds.binding.type := by
        rw [bounds.typeEq]
        exact ⟨current, lower, upper⟩)
      (evalBody : EvalBraced functions body (Umgebung.erweitere env bounds.binding index) inner)
      (envNext : Umgebung before)
      (shrunk : Outcome.shrink [bounds.binding] rfl inner = .normal envNext)
      (nextEval : EvalRangeFrom functions name bounds (current + 1) (by omega) body envNext outcome) :
      EvalRangeFrom functions name bounds current fromStart body env (eq.symm ▸ outcome)
  | stepAbrupt {result : Option (Ty .value)} {before after : Scope} (name : Identifier) (bounds : RangeBounds)
      (current : Int) (fromStart : bounds.start ≤ current)
      (body : BBraced result (bounds.binding :: before)) (env : Umgebung before)
      (outcome : Outcome result before) (eq : after = before)
      (inside : current ≤ bounds.stop)
      (lower : bounds.rlo ≤ current) (upper : current ≤ bounds.rhi)
      (inner : Outcome result (bounds.binding :: before))
      (index : Wert bounds.binding.type := by
        rw [bounds.typeEq]
        exact ⟨current, lower, upper⟩)
      (evalBody : EvalBraced functions body (Umgebung.erweitere env bounds.binding index) inner)
      (abrupt : Outcome result before)
      (shrunk : Outcome.shrink [bounds.binding] rfl inner = abrupt)
      (prop : Outcome.propagate abrupt outcome) :
      EvalRangeFrom functions name bounds current fromStart body env (eq.symm ▸ outcome)
end

end Gabbro.Core.Base.Den

end
