module

public import Core.Sicherheit.Base.Den.Helpers

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- A denotational subject: one structured tree together with the environment in which it runs and
    any extra data its evaluation needs. The result type is carried by the subject itself, so a call
    evaluates its callee body at that function's result without any transport equality. -/
inductive DenSubject : Type where
  | stmt {result : Option (Ty .value)} {before after : Scope} :
      BStmt result before after → DenEnv before → DenSubject
  | block {result : Option (Ty .value)} {before after : Scope} :
      BBlock result before after → DenEnv before → DenSubject
  | braced {result : Option (Ty .value)} {before : Scope} :
      BBraced result before → DenEnv before → DenSubject
  | core {result : Option (Ty .value)} {before after : Scope} :
      BCore result before after → DenEnv before → DenSubject
  | arms {result : Option (Ty .value)} {before : Scope} {allow : Bool}
      {labels : List Identifier} {payloads : List (Option (Ty .value))} :
      Nat → Option DenValue → BVariantArms result before allow labels payloads →
      DenEnv before → DenSubject
  | range {result : Option (Ty .value)} {before : Scope} (name : Identifier) (bounds : RangeBounds)
      (current : Int) (fromStart : bounds.start ≤ current)
      (body : BBraced result (bounds.binding :: before)) (env : DenEnv before) : DenSubject

/-- The result type carried by a denotational subject. -/
def DenSubject.result : DenSubject → Option (Ty .value)
  | .stmt (result := r) _ _ => r
  | .block (result := r) _ _ => r
  | .braced (result := r) _ _ => r
  | .core (result := r) _ _ => r
  | .arms (result := r) _ _ _ _ => r
  | .range (result := r) _ _ _ _ _ _ => r

/-- The scope in which a denotational subject leaves its outcome. -/
def DenSubject.scope : DenSubject → Scope
  | .stmt (after := a) _ _ => a
  | .block (after := a) _ _ => a
  | .braced (before := b) _ _ => b
  | .core (after := a) _ _ => a
  | .arms (before := b) _ _ _ _ => b
  | .range (before := b) _ _ _ _ _ _ => b

/-- Big-step evaluation of one denotational subject. The relation is structural over the subject
    tree: no program counter, no continuation frame and no reference to `baseStep` occur in its
    definition. An error is an ordinary outcome, so every rule is total in the operand. Recursive
    calls name their own subject, so a callee body is evaluated at the callee's own result. -/
inductive Den (functions : List BFunction) : (subject : DenSubject) →
    Outcome subject.result subject.scope → Prop where
  | empty {result : Option (Ty .value)} {scope : Scope} (env : DenEnv scope) :
      Den functions (DenSubject.stmt (.empty : BStmt result scope scope) env) (.normal env)
  | seqNormal {result : Option (Ty .value)} {before middle after : Scope}
      (first : BStmt result before middle) (second : BStmt result middle after)
      (env : DenEnv before) (envMiddle : DenEnv middle) (outcome : Outcome result after)
      (headEval : Den functions (DenSubject.stmt first env) (.normal envMiddle))
      (tailEval : Den functions (DenSubject.stmt second envMiddle) outcome) :
      Den functions (DenSubject.stmt (.seq first second) env) outcome
  | seqAbrupt {result : Option (Ty .value)} {before middle after : Scope}
      (first : BStmt result before middle) (second : BStmt result middle after)
      (env : DenEnv before) (abrupt : Outcome result middle) (outcome : Outcome result after)
      (headEval : Den functions (DenSubject.stmt first env) abrupt)
      (prop : Outcome.propagate abrupt outcome) :
      Den functions (DenSubject.stmt (.seq first second) env) outcome
  | core {result : Option (Ty .value)} {before after : Scope} (form)
      (env : DenEnv before) (outcome : Outcome result after)
      (eval : Den functions (DenSubject.core form env) outcome) :
      Den functions (DenSubject.stmt (.core form) env) outcome
  | memory {result : Option (Ty .value)} {before after : Scope} (form : BMemory result before after)
      (env : DenEnv before) :
      Den functions (DenSubject.stmt (.memory form) env) (.error .ungueltigerWert)
  | concurrency {result : Option (Ty .value)} {before after : Scope}
      (form : BConcurrency result before after) (env : DenEnv before) :
      Den functions (DenSubject.stmt (.concurrency form) env) (.error .ungueltigerWert)
  | external {result : Option (Ty .value)} {before after : Scope}
      (form : BExternal result before after) (env : DenEnv before) :
      Den functions (DenSubject.stmt (.external form) env) (.error .ungueltigerWert)
  | security {result : Option (Ty .value)} {before after : Scope}
      (form : BSecurity result before after) (env : DenEnv before) :
      Den functions (DenSubject.stmt (.security form) env) (.error .ungueltigerWert)
  | done {result : Option (Ty .value)} {scope : Scope} (env : DenEnv scope) :
      Den functions (DenSubject.block (.done : BBlock result scope scope) env) (.normal env)
  | blockNormal {result : Option (Ty .value)} {before middle after : Scope}
      (first : BStmt result before middle) (rest : BBlock result middle after)
      (env : DenEnv before) (envMiddle : DenEnv middle) (outcome : Outcome result after)
      (headEval : Den functions (DenSubject.stmt first env) (.normal envMiddle))
      (tailEval : Den functions (DenSubject.block rest envMiddle) outcome) :
      Den functions (DenSubject.block (.step first rest) env) outcome
  | blockAbrupt {result : Option (Ty .value)} {before middle after : Scope}
      (first : BStmt result before middle) (rest : BBlock result middle after)
      (env : DenEnv before) (abrupt : Outcome result middle) (outcome : Outcome result after)
      (headEval : Den functions (DenSubject.stmt first env) abrupt)
      (prop : Outcome.propagate abrupt outcome) :
      Den functions (DenSubject.block (.step first rest) env) outcome
  | braces {result : Option (Ty .value)} {before afterInner : Scope}
      (block : BBlock result before afterInner) (env : DenEnv before)
      (inner : Outcome result afterInner)
      (eval : Den functions (DenSubject.block block env) inner) :
      Den functions (DenSubject.braced (.braces block) env)
        (Outcome.shrink (BBlock.bindings block) (BBlock.bindings_append block) inner)
  | letImmutable {result : Option (Ty .value)} {before : Scope} (name : Identifier)
      (ordinary : name.val ≠ "mut".toList) (value : Expr before ty) (env : DenEnv before) :
      Den functions (DenSubject.core (.letImmutable name ordinary value) env)
        (.normal (DenEnv.ofEnv (Umgebung.erweitere env.toEnv
          ⟨name, exprType value, false, false, false⟩ (value.wert env.toEnv))))
  | letMutable {result : Option (Ty .value)} {before : Scope} (name : Identifier)
      (ordinary : ordinaryLocal name) (written : WrittenType) (valid : written.valid before)
      (value : Expr before ty) (fits : Fits ty written.type) (env : DenEnv before) :
      Den functions (DenSubject.core (.letMutable name ordinary written valid value fits) env)
        (.normal (DenEnv.ofEnv (Umgebung.erweitere env.toEnv (written.binding name true false)
          (Wert.widen (exprType value) written.type fits (value.wert env.toEnv)))))
  | letMutableValue {result : Option (Ty .value)} {before : Scope} (name : Identifier)
      (ordinary : ordinaryLocal name) (value : Expr before ty) (env : DenEnv before) :
      Den functions (DenSubject.core (.letMutableValue name ordinary value) env)
        (.normal (DenEnv.ofEnv (Umgebung.erweitere env.toEnv
          ⟨name, exprType value, true, false, false⟩ (value.wert env.toEnv))))
  | assign {result : Option (Ty .value)} {before : Scope} (ref : Local before (.int lo hi))
      (visible : ref.visible) (writable : ref.binding.mutable = true)
      (value : Expr before (.int valueLo valueHi)) (fits : Fits (.int valueLo valueHi) (.int lo hi))
      (env : DenEnv before) :
      Den functions (DenSubject.core (.assign ref visible writable value fits) env)
        (if exprDividesByZero env.toEnv value then .error .ungueltigerWert
         else .normal (DenEnv.ofEnv (Umgebung.update ref
           (Wert.widen (exprType value) (.int lo hi) fits (value.wert env.toEnv)) env.toEnv)))
  | assignField {result : Option (Ty .value)} {before : Scope}
      (ref : Local before (recordValueType name labels types)) (visible : ref.visible)
      (writable : ref.binding.mutable = true) (field : Identifier) (index : Fin types.length)
      (written : RecordFieldAt labels field index.val) (value : Expr before source)
      (fits : Fits source (types.get index)) (env : DenEnv before) :
      Den functions (DenSubject.core
        (.assignField ref visible writable field index written value fits) env)
        (if exprDividesByZero env.toEnv value then .error .ungueltigerWert
         else .normal (DenEnv.ofEnv (Umgebung.update ref
           (let old : Wert (recordValueType name labels types) := env.toEnv ref;
            tupleSet types index (Wert.widen (exprType value) (types.get index) fits (value.wert env.toEnv)) old) env.toEnv)))
  | iteTrue {result : Option (Ty .value)} {before : Scope} (condition : Expr before .bool)
      (yes no : BBraced result before) (env : DenEnv before) (outcome : Outcome result before)
      (holds : exprBool env.toEnv condition = true)
      (eval : Den functions (DenSubject.braced yes env) outcome) :
      Den functions (DenSubject.core (.ite condition yes no) env) outcome
  | iteFalse {result : Option (Ty .value)} {before : Scope} (condition : Expr before .bool)
      (yes no : BBraced result before) (env : DenEnv before) (outcome : Outcome result before)
      (holds : exprBool env.toEnv condition = false)
      (eval : Den functions (DenSubject.braced no env) outcome) :
      Den functions (DenSubject.core (.ite condition yes no) env) outcome
  | variantZero {result : Option (Ty .value)} {before : Scope}
      (value : Expr before (variantValueType name labels payloads))
      (arms : BVariantArms result before false labels payloads) (env : DenEnv before)
      (zero : exprDividesByZero env.toEnv value = true) :
      Den functions (DenSubject.core (.variantMatch value arms) env)
        (.error .ungueltigerWert)
  | variantOk {result : Option (Ty .value)} {before : Scope}
      (value : Expr before (variantValueType name labels payloads))
      (arms : BVariantArms result before false labels payloads) (env : DenEnv before)
      (outcome : Outcome result before) (safe : exprDividesByZero env.toEnv value = false)
      (eval : Den functions (DenSubject.arms (denVariantSelection env.toEnv value).1
        (denVariantSelection env.toEnv value).2 arms env) outcome) :
      Den functions (DenSubject.core (.variantMatch value arms) env) outcome
  | optionSome {result : Option (Ty .value)} {before : Scope}
      (value : Expr before (indexOptionType count)) (binder : Identifier)
      (ordinary : ordinaryLocal binder) (someBranch : BBraced result (⟨binder, indexType count, false, false, false⟩ :: before))
      (noneBranch : BBraced result before) (env : DenEnv before) (payload : Wert (indexType count))
      (selected : optionPayload (value.wert env.toEnv) = some payload) (outcome : Outcome result before)
      (inner : Outcome result (⟨binder, indexType count, false, false, false⟩ :: before))
      (evalBody : Den functions (DenSubject.braced someBranch
        (DenEnv.ofEnv (Umgebung.erweitere env.toEnv ⟨binder, indexType count, false, false, false⟩ payload))) inner)
      (shrink : outcome = Outcome.shrink [⟨binder, indexType count, false, false, false⟩] rfl inner) :
      Den functions (DenSubject.core
        (.optionMatch value binder ordinary someBranch noneBranch) env) outcome
  | optionNone {result : Option (Ty .value)} {before : Scope}
      (value : Expr before (indexOptionType count)) (binder : Identifier)
      (ordinary : ordinaryLocal binder) (someBranch : BBraced result (⟨binder, indexType count, false, false, false⟩ :: before))
      (noneBranch : BBraced result before) (env : DenEnv before) (outcome : Outcome result before)
      (selected : optionPayload (value.wert env.toEnv) = none)
      (eval : Den functions (DenSubject.braced noneBranch env) outcome) :
      Den functions (DenSubject.core
        (.optionMatch value binder ordinary someBranch noneBranch) env) outcome
  | whileFalse {result : Option (Ty .value)} {before : Scope} (condition : Expr before .bool)
      (measure : Measure before) (body : BBraced result before) (env : DenEnv before)
      (holds : exprBool env.toEnv condition = false) :
      Den functions (DenSubject.core (.whileMeasure condition measure body) env) (.normal env)
  | whileNormal {result : Option (Ty .value)} {before : Scope} (condition : Expr before .bool)
      (measure : Measure before) (body : BBraced result before)
      (env : DenEnv before) (envBody : DenEnv before) (outcome : Outcome result before)
      (holds : exprBool env.toEnv condition = true)
      (evalBody : Den functions (DenSubject.braced body env) (.normal envBody))
      (descent : measureValue envBody.toEnv measure < measureValue env.toEnv measure)
      (loop : Den functions (DenSubject.core (.whileMeasure condition measure body) envBody) outcome) :
      Den functions (DenSubject.core (.whileMeasure condition measure body) env) outcome
  | whileBadMeasure {result : Option (Ty .value)} {before : Scope} (condition : Expr before .bool)
      (measure : Measure before) (body : BBraced result before)
      (env : DenEnv before) (envBody : DenEnv before)
      (holds : exprBool env.toEnv condition = true)
      (evalBody : Den functions (DenSubject.braced body env) (.normal envBody))
      (bad : ¬ measureValue envBody.toEnv measure < measureValue env.toEnv measure) :
      Den functions (DenSubject.core (.whileMeasure condition measure body) env)
        (.error .ungueltigerWert)
  | whileAbrupt {result : Option (Ty .value)} {before : Scope} (condition : Expr before .bool)
      (measure : Measure before) (body : BBraced result before)
      (env : DenEnv before) (abrupt : Outcome result before) (outcome : Outcome result before)
      (holds : exprBool env.toEnv condition = true)
      (evalBody : Den functions (DenSubject.braced body env) abrupt)
      (prop : Outcome.propagate abrupt outcome) :
      Den functions (DenSubject.core (.whileMeasure condition measure body) env) outcome
  | forRange {result : Option (Ty .value)} {before : Scope} (name : Identifier)
      (ordinary : ordinaryLocal name) (lo : Expr before (.int low lowHi)) (hi : Expr before (.int highLo high))
      (staticLo : lo.static) (staticHi : hi.static) (env : DenEnv before)
      (body : BBraced result ((denRangeBounds name env.toEnv lo hi).binding :: before))
      (outcome : Outcome result before)
      (eval : Den functions (DenSubject.range name (denRangeBounds name env.toEnv lo hi)
        (lo.wert env.toEnv).wert (le_refl _) body env) outcome) :
      Den functions (DenSubject.core
        (.forRange name ordinary lo hi staticLo staticHi body) env) outcome
  | foreverAbrupt {result : Option (Ty .value)} {before : Scope} (label : Option Identifier)
      (body : BBraced result before) (env : DenEnv before) (abrupt : Outcome result before)
      (outcome : Outcome result before)
      (evalBody : Den functions (DenSubject.braced body env) abrupt) (prop : Outcome.propagate abrupt outcome)
      (unmatched : denBreakMatches label abrupt = false) :
      Den functions (DenSubject.core (.forever label body) env) outcome
  | foreverBreak {result : Option (Ty .value)} {before : Scope} (label : Identifier)
      (body : BBraced result before) (env : DenEnv before) (pack : EnvPack)
      (evalBody : Den functions (DenSubject.braced body env) ((.broke label pack) : Outcome result before)) :
      Den functions (DenSubject.core (.forever (some label) body) env) (.normal env)
  | foreverNormal {result : Option (Ty .value)} {before : Scope} (label : Option Identifier)
      (body : BBraced result before) (env : DenEnv before) (envBody : DenEnv before)
      (outcome : Outcome result before)
      (evalBody : Den functions (DenSubject.braced body env) (.normal envBody))
      (loop : Den functions (DenSubject.core (.forever label body) envBody) outcome) :
      Den functions (DenSubject.core (.forever label body) env) outcome
  | callMissing {result : Option (Ty .value)} {before : Scope} (callee : DirectCall before)
      (env : DenEnv before) (missing : findFunction functions callee.name = none) :
      Den functions (DenSubject.core (.callDirect callee) env)
        (.error (.ungueltigerRuf callee.name))
  | callBindFail {result : Option (Ty .value)} {before : Scope} (callee : DirectCall before)
      (env : DenEnv before) (fn : BFunction) (found : findFunction functions callee.name = some fn)
      (failed : bindArgsFor env.toEnv callee.args fn.parameters = none) :
      Den functions (DenSubject.core (.callDirect callee) env)
        (.error .ungueltigerWert)
  | callOk {result : Option (Ty .value)} {before : Scope} (callee : DirectCall before)
      (env : DenEnv before) (fn : BFunction) (calleeEnv : DenEnv fn.parameters.reverse)
      (outcome : Outcome result before) (found : findFunction functions callee.name = some fn)
      (bound : bindArgsFor env.toEnv callee.args fn.parameters = (some calleeEnv.toEnv : Option (Umgebung fn.parameters.reverse)))
      (inner : Outcome fn.result fn.parameters.reverse)
      (evalBody : Den functions (DenSubject.braced fn.body calleeEnv) inner)
      (finish : VoidCallResult env.toEnv inner outcome) :
      Den functions (DenSubject.core (.callDirect callee) env) outcome
  | indirectMissing {result : Option (Ty .value)} {before : Scope}
      (target : Expr before (.int lo hi)) (args : List (TypedExpr before)) (env : DenEnv before)
      (missing : functions[(target.wert env.toEnv).wert.toNat]? = none) :
      Den functions (DenSubject.core (.callIndirect target args) env)
        (.error .ungueltigerWert)
  | indirectBindFail {result : Option (Ty .value)} {before : Scope}
      (target : Expr before (.int lo hi)) (args : List (TypedExpr before)) (env : DenEnv before)
      (fn : BFunction) (present : functions[(target.wert env.toEnv).wert.toNat]? = some fn)
      (failed : bindArgsFor env.toEnv args fn.parameters = none) :
      Den functions (DenSubject.core (.callIndirect target args) env)
        (.error .ungueltigerWert)
  | indirectOk {result : Option (Ty .value)} {before : Scope}
      (target : Expr before (.int lo hi)) (args : List (TypedExpr before)) (env : DenEnv before)
      (fn : BFunction) (calleeEnv : DenEnv fn.parameters.reverse) (outcome : Outcome result before)
      (present : functions[(target.wert env.toEnv).wert.toNat]? = some fn)
      (bound : bindArgsFor env.toEnv args fn.parameters = (some calleeEnv.toEnv : Option (Umgebung fn.parameters.reverse)))
      (inner : Outcome fn.result fn.parameters.reverse)
      (evalBody : Den functions (DenSubject.braced fn.body calleeEnv) inner)
      (finish : VoidCallResult env.toEnv inner outcome) :
      Den functions (DenSubject.core (.callIndirect target args) env) outcome
  | returnValueError {result : Option (Ty .value)} {before : Scope}
      (declared : result = some expected) (value : Expr before ty) (fits : Fits ty expected)
      (env : DenEnv before) (zero : exprDividesByZero env.toEnv value = true) :
      Den functions (DenSubject.core (.returnValue declared value fits) env)
        (.error .ungueltigerWert)
  | returnValueOk {result : Option (Ty .value)} {before : Scope}
      (declared : result = some expected) (value : Expr before ty) (fits : Fits ty expected)
      (env : DenEnv before) (safe : exprDividesByZero env.toEnv value = false) :
      Den functions (DenSubject.core (.returnValue declared value fits) env)
        (.returned (some ⟨expected, Wert.widen (exprType value) expected fits (value.wert env.toEnv)⟩))
  | returnVoid {result : Option (Ty .value)} {before : Scope} (declared : result = none)
      (env : DenEnv before) :
      Den functions (DenSubject.core (.returnVoid declared) env) (.returned none)
  | break {result : Option (Ty .value)} {before : Scope} (label : Identifier) (env : DenEnv before) :
      Den functions (DenSubject.core (.break label) env) (.broke label ⟨env.toEnv⟩)
  | letTuple {result : Option (Ty .value)} {before : Scope} (pattern : TuplePattern)
      (annotation : Option WrittenType) (checked : pattern.valid before annotation (first :: second :: types))
      (value : Expr before (tupleType (first :: second :: types))) (env : DenEnv before) :
      Den functions (DenSubject.core (.letTuple pattern annotation checked value) env)
        (match prependSlots env.toEnv (tupleNamedSlots pattern (tupleTypes value) (value.wert env.toEnv))
            (pattern.bindings (tupleTypes value)) with
         | none => .error .ungueltigerWert
         | some extended => .normal (DenEnv.ofEnv extended))
  | letOption {result : Option (Ty .value)} {before : Scope} (mutable : Bool)
      (name : Identifier) (ordinary : ordinaryLocal name) (carrier : Identifier)
      (resolved : before.carrierCount carrier = some count) (initializer : OptionInitializer before count)
      (env : DenEnv before) :
      Den functions (DenSubject.core
        (.letOption mutable name ordinary carrier resolved initializer) env)
        (.normal (DenEnv.ofEnv (Umgebung.erweitere env.toEnv
          ⟨name, indexOptionType count, mutable, false, false⟩
          (match initializer with
           | .absent => optionAbsent
           | .present expression fits =>
               optionPresent (Wert.widen (exprType expression) (indexType _) fits (expression.wert env.toEnv))))))
  | bindMissing {result : Option (Ty .value)} {before : Scope} (name : Identifier)
      (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name) (written : WrittenType)
      (valid : written.valid before) (call : DirectCall before) (env : DenEnv before)
      (missing : findFunction functions call.name = none) :
      Den functions (DenSubject.core
        (.bindCall name ordinary written valid call) env)
        (.error (.ungueltigerRuf call.name))
  | bindFail {result : Option (Ty .value)} {before : Scope} (name : Identifier)
      (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name) (written : WrittenType)
      (valid : written.valid before) (call : DirectCall before) (env : DenEnv before) (fn : BFunction)
      (found : findFunction functions call.name = some fn)
      (failed : bindArgsFor env.toEnv call.args fn.parameters = none) :
      Den functions (DenSubject.core
        (.bindCall name ordinary written valid call) env)
        (.error .ungueltigerWert)
  | bindOk {result : Option (Ty .value)} {before : Scope} (name : Identifier)
      (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name) (written : WrittenType)
      (valid : written.valid before) (call : DirectCall before) (env : DenEnv before) (fn : BFunction)
      (calleeEnv : DenEnv fn.parameters.reverse)
      (outcome : Outcome result (written.binding name false false :: before))
      (found : findFunction functions call.name = some fn)
      (bound : bindArgsFor env.toEnv call.args fn.parameters = (some calleeEnv.toEnv : Option (Umgebung fn.parameters.reverse)))
      (inner : Outcome fn.result fn.parameters.reverse)
      (evalBody : Den functions (DenSubject.braced fn.body calleeEnv) inner)
      (finish : BindCallResult env.toEnv (written.binding name false false) inner outcome) :
      Den functions (DenSubject.core
        (.bindCall name ordinary written valid call) env) outcome
  | returnOption {result : Option (Ty .value)} {before : Scope}
      (declared : result = some (indexOptionType count)) (initializer : OptionInitializer before count)
      (env : DenEnv before) :
      Den functions (DenSubject.core (.returnOption declared initializer) env)
        (.returned (some ⟨indexOptionType count,
          match initializer with
          | .absent => optionAbsent
          | .present expression fits =>
              optionPresent (Wert.widen (exprType expression) (indexType _) fits (expression.wert env.toEnv))⟩))
  | narrowOk {result : Option (Ty .value)} {before : Scope} (source : Local before (.int lo hi))
      (visible : source.visible) (publicSource : source.binding.secret = false) (lower upper : Int)
      (ordered : lower ≤ upper) (failure : NarrowFailure result before) (env : DenEnv before)
      (inside : lower ≤ (env.toEnv source).wert ∧ (env.toEnv source).wert ≤ upper) :
      Den functions (DenSubject.core
        (.narrowElse source visible publicSource lower upper ordered failure) env)
        (.normal (DenEnv.ofEnv (Umgebung.erweitere env.toEnv
          (narrowBinding source lower upper) (by
            dsimp only [narrowBinding]
            exact ⟨(env.toEnv source).wert, max_le (env.toEnv source).unten inside.1,
              le_min (env.toEnv source).oben inside.2⟩))))
  | narrowFailVoid {result : Option (Ty .value)} {before : Scope}
      (source : Local before (.int lo hi)) (visible : source.visible)
      (publicSource : source.binding.secret = false) (lower upper : Int) (ordered : lower ≤ upper)
      (declared : result = none) (env : DenEnv before)
      (outside : ¬ (lower ≤ (env.toEnv source).wert ∧ (env.toEnv source).wert ≤ upper)) :
      Den functions (DenSubject.core
        (.narrowElse source visible publicSource lower upper ordered (.void declared)) env)
        (.returned none)
  | narrowFailValueZero {result : Option (Ty .value)} {before : Scope}
      (source : Local before (.int lo hi)) (visible : source.visible)
      (publicSource : source.binding.secret = false) (lower upper : Int) (ordered : lower ≤ upper)
      (declared : result = some expected) (value : Expr before ty) (fits : Fits ty expected)
      (env : DenEnv before)
      (outside : ¬ (lower ≤ (env.toEnv source).wert ∧ (env.toEnv source).wert ≤ upper))
      (zero : exprDividesByZero env.toEnv value = true) :
      Den functions (DenSubject.core
        (.narrowElse source visible publicSource lower upper ordered (.value declared value fits)) env)
        (.error .ungueltigerWert)
  | narrowFailValueOk {result : Option (Ty .value)} {before : Scope}
      (source : Local before (.int lo hi)) (visible : source.visible)
      (publicSource : source.binding.secret = false) (lower upper : Int) (ordered : lower ≤ upper)
      (declared : result = some expected) (value : Expr before ty) (fits : Fits ty expected)
      (env : DenEnv before)
      (outside : ¬ (lower ≤ (env.toEnv source).wert ∧ (env.toEnv source).wert ≤ upper))
      (safe : exprDividesByZero env.toEnv value = false) :
      Den functions (DenSubject.core
        (.narrowElse source visible publicSource lower upper ordered (.value declared value fits)) env)
        (.returned (some ⟨expected, Wert.widen (exprType value) expected fits (value.wert env.toEnv)⟩))
  | armsExhausted {result : Option (Ty .value)} {before : Scope} {allow : Bool} {labels : List Identifier} {payloads : List (Option (Ty .value))}
      (index : Nat) (payload : Option DenValue) (env : DenEnv before) :
      Den functions (DenSubject.arms index payload (.done : BVariantArms result before allow [] []) env)
        (.error .ungueltigerWert)
  | nullaryHere {result : Option (Ty .value)} {before : Scope} {allow : Bool} {labels : List Identifier} {payloads : List (Option (Ty .value))}
      (label : Identifier) (caseName : label.val ≠ ['_']) (body : BBraced result before)
      (rest : BVariantArms result before true labels payloads) (env : DenEnv before)
      (outcome : Outcome result before) (here : index = 0)
      (eval : Den functions (DenSubject.braced body env) outcome) :
      Den functions (DenSubject.arms index payload (.nullary label caseName body rest) env) outcome
  | nullaryLater {result : Option (Ty .value)} {before : Scope} {allow : Bool} {labels : List Identifier} {payloads : List (Option (Ty .value))}
      (label : Identifier) (caseName : label.val ≠ ['_']) (body : BBraced result before)
      (rest : BVariantArms result before true labels payloads) (env : DenEnv before)
      (outcome : Outcome result before) (later : index ≠ 0)
      (eval : Den functions (DenSubject.arms (index - 1) payload rest env) outcome) :
      Den functions (DenSubject.arms index payload (.nullary label caseName body rest) env) outcome
  | payloadHere {result : Option (Ty .value)} {before : Scope} {allow : Bool} {labels : List Identifier} {payloads : List (Option (Ty .value))}
      (label binder : Identifier) (ordinary : ordinaryLocal binder)
      (body : BBraced result (payloadBinding binder armType :: before))
      (rest : BVariantArms result before true labels payloads) (env : DenEnv before)
      (value : DenValue) (outcome : Outcome result before) (here : index = 0)
      (selected : payload = some value) (typeEq : value.1 = armType)
      (inner : Outcome result (payloadBinding binder armType :: before))
      (evalBody : Den functions (DenSubject.braced body
        (DenEnv.ofEnv (Umgebung.erweitere env.toEnv (payloadBinding binder armType) (cast (congrArg Wert typeEq) value.2)))) inner)
      (shrink : outcome = Outcome.shrink [payloadBinding binder armType] rfl inner) :
      Den functions (DenSubject.arms index payload (.payload label binder ordinary body rest) env) outcome
  | payloadLater {result : Option (Ty .value)} {before : Scope} {allow : Bool} {labels : List Identifier} {payloads : List (Option (Ty .value))}
      (label binder : Identifier) (ordinary : ordinaryLocal binder)
      (body : BBraced result (payloadBinding binder armType :: before))
      (rest : BVariantArms result before true labels payloads) (env : DenEnv before)
      (outcome : Outcome result before) (later : index ≠ 0)
      (eval : Den functions (DenSubject.arms (index - 1) payload rest env) outcome) :
      Den functions (DenSubject.arms index payload (.payload label binder ordinary body rest) env) outcome
  | wildcard {result : Option (Ty .value)} {before : Scope} {allow : Bool} {labels : List Identifier} {payloads : List (Option (Ty .value))}
      (body : BBraced result before) (nonempty : labels ≠ [])
      (shape : labels.length = payloads.length) (env : DenEnv before)
      (outcome : Outcome result before)
      (eval : Den functions (DenSubject.braced body env) outcome) :
      Den functions (DenSubject.arms index payload (.wildcard body nonempty shape) env) outcome
  | rangeDone {result : Option (Ty .value)} {before : Scope} (name : Identifier) (bounds : RangeBounds)
      (current : Int) (fromStart : bounds.start ≤ current)
      (body : BBraced result (bounds.binding :: before)) (env : DenEnv before)
      (past : bounds.stop < current) :
      Den functions (DenSubject.range name bounds current fromStart body env) (.normal env)
  | rangeStepNormal {result : Option (Ty .value)} {before : Scope} (name : Identifier) (bounds : RangeBounds)
      (current : Int) (fromStart : bounds.start ≤ current)
      (body : BBraced result (bounds.binding :: before)) (env : DenEnv before)
      (outcome : Outcome result before)
      (inside : current ≤ bounds.stop) (lower : bounds.rlo ≤ current) (upper : current ≤ bounds.rhi)
      (inner : Outcome result (bounds.binding :: before))
      (index : Wert bounds.binding.type := by rw [bounds.typeEq]; exact ⟨current, lower, upper⟩)
      (evalBody : Den functions (DenSubject.braced body
        (DenEnv.ofEnv (Umgebung.erweitere env.toEnv bounds.binding index))) inner)
      (envNext : DenEnv before) (shrunk : Outcome.shrink [bounds.binding] rfl inner = .normal envNext)
      (nextEval : Den functions (DenSubject.range name bounds (current + 1) (by omega) body envNext) outcome) :
      Den functions (DenSubject.range name bounds current fromStart body env) outcome
  | rangeStepAbrupt {result : Option (Ty .value)} {before : Scope} (name : Identifier) (bounds : RangeBounds)
      (current : Int) (fromStart : bounds.start ≤ current)
      (body : BBraced result (bounds.binding :: before)) (env : DenEnv before)
      (outcome : Outcome result before)
      (inside : current ≤ bounds.stop) (lower : bounds.rlo ≤ current) (upper : current ≤ bounds.rhi)
      (inner : Outcome result (bounds.binding :: before))
      (index : Wert bounds.binding.type := by rw [bounds.typeEq]; exact ⟨current, lower, upper⟩)
      (evalBody : Den functions (DenSubject.braced body
        (DenEnv.ofEnv (Umgebung.erweitere env.toEnv bounds.binding index))) inner)
      (abrupt : Outcome result before) (shrunk : Outcome.shrink [bounds.binding] rfl inner = abrupt)
      (prop : Outcome.propagate abrupt outcome) :
      Den functions (DenSubject.range name bounds current fromStart body env) outcome

end Gabbro.Core.Base.Den

end
