module

public import Core.Sicherheit.Base.Den.Sound
public import Core.Sicherheit.Base.Impl.Measures

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

theorem Den.empty_sound_general {functions : List BFunction} {scope : Scope}
    (env : Umgebung scope) {result : Option (Ty .value)}
    (rest : BCont scope) :
    ∃ c, BaseSteps (startOfSubject
      (DenSubject.stmt (.empty : BStmt result scope scope) (DenEnv.ofEnv env)) rest functions) c ∧
      DenTarget functions rest ((.normal (DenEnv.ofEnv env)) : Outcome result scope) c := by
  let mid : BaseConfig := mk env
    (BCont.cons (BFrame.block (BBlock.done : BBlock result scope scope)) rest) .running functions
  let final : BaseConfig := mk env rest .running functions
  refine ⟨final, ?_, ?_⟩
  · refine .tail (next := mid) ?s1 (.tail (next := final) ?s2 .refl)
    · unfold BaseStep baseStep stepFrameTotal stepFrame stepBlock stepStmt advance startOfSubject
      unfold mid
      rfl
    · unfold BaseStep baseStep stepFrameTotal stepFrame stepBlock
      unfold mid final
      rfl
  · unfold final
    simp only [DenTarget]
    congr

/-- A memory statement halts at its own environment; the held configuration realises the
    denotational error outcome without depending on the continuation below it. -/
theorem Den.memory_sound_general {functions : List BFunction} {before after : Scope}
    (env : Umgebung before) {result : Option (Ty .value)} (form : BMemory result before after)
    (rest : BCont after) :
    ∃ c, BaseSteps (startOfSubject
      (DenSubject.stmt (.memory form) (DenEnv.ofEnv env)) rest functions) c ∧
      DenTarget functions rest ((.error .ungueltigerWert) : Outcome result after) c := by
  let final : BaseConfig := mk env BCont.nil (.held .ungueltigerWert) functions
  refine ⟨final, ?_, ?_⟩
  · refine .tail (next := final) ?step .refl
    unfold BaseStep baseStep stepFrameTotal stepFrame stepBlock stepStmt startOfSubject
    unfold final
    rfl
  · unfold final
    constructor <;> rfl

/-- A core form whose step advances with an extended environment reaches its normal target in one
     counted step: `startOfSubject` already performs the core step, and the trailing done block then
     pops itself. The argument is the operational step equality, proved once per constructor. -/
theorem Den.coreNormalSound {functions : List BFunction} {before after : Scope}
    {result : Option (Ty .value)} (env : DenEnv before) (form : BCore result before after)
    (extended : Umgebung after) (rest : BCont after)
    (hstart : startOfSubject (DenSubject.core form env) rest functions =
      mk extended (BCont.cons (BFrame.block (BBlock.done : BBlock result after after)) rest)
        .running functions) :
    ∃ c, BaseSteps (startOfSubject (DenSubject.core form env) rest functions) c ∧
      DenTarget functions rest (.normal (DenEnv.ofEnv extended) : Outcome result after) c := by
  let mid : BaseConfig := mk extended
    (BCont.cons (BFrame.block (BBlock.done : BBlock result after after)) rest) .running functions
  let final : BaseConfig := mk extended rest .running functions
  refine ⟨final, ?_, ?_⟩
  · rw [hstart]
    refine .tail (next := final) ?stepFinal .refl
    unfold BaseStep baseStep stepFrameTotal stepFrame stepBlock
    unfold final
    rfl
  · unfold final
    simp only [DenTarget]
    congr

/-- A core form whose step is already held at a reason realises the error outcome. A held
     configuration takes no step, so the run is the identity run at that configuration. -/
theorem Den.coreErrorSound {functions : List BFunction} {before after : Scope}
    {result : Option (Ty .value)} (env : DenEnv before) (form : BCore result before after)
    (kind : Abschluss) (rest : BCont after) (target : BaseConfig)
    (start : startOfSubject (DenSubject.core form env) rest functions = target)
    (held : target.status = .held kind) :
    ∃ c, BaseSteps (startOfSubject (DenSubject.core form env) rest functions) c ∧
      DenTarget functions rest (.error kind : Outcome result after) c := by
  refine ⟨target, ?_, ?_⟩
  · rw [start]
    exact .refl
  · constructor
    · exact held
    · cases target with
      | mk env' rest' status' funcs' =>
          dsimp only [BaseConfig.status] at held
          subst status'
          rfl

/-- A core form whose step returns a value reaches the denotational return outcome. The return
     search is computed by `stepCore`; the target asks for the same search in the outer continuation,
     and the two agree because the search skips the trailing done block. -/
theorem Den.coreReturnSound {functions : List BFunction} {before after : Scope}
    {result : Option (Ty .value)} (env : DenEnv before) (form : BCore result before after)
    (slot : Option Slot) (envAfter : Umgebung after) (rest : BCont after) (target : BaseConfig)
    (start : startOfSubject (DenSubject.core form env) rest functions = target)
    (search : target =
      (seekReturn slot envAfter functions
        (restCont (BBlock.done : BBlock result after after) rest)).getD
        (mk envAfter BCont.nil (.done slot) functions)) :
    ∃ c, BaseSteps (startOfSubject (DenSubject.core form env) rest functions) c ∧
      DenTarget functions rest (.returned slot : Outcome result after) c := by
  refine ⟨target, ?_, ?_⟩
  · rw [start]
    exact .refl
  · refine ⟨envAfter, ?_⟩
    rw [search]
    unfold restCont
    simp only [seekReturn]

/-- An immutable binding reaches its normal outcome: the core step installs the local and the
     trailing done block pops itself. -/
theorem Den.letImmutable_sound {functions : List BFunction} {before : Scope}
    {result : Option (Ty .value)} (name : Identifier) (ordinary : name.val ≠ "mut".toList)
    (value : Expr before ty) (env : DenEnv before)
    (rest : BCont (⟨name, exprType value, false, false, false⟩ :: before)) :
    ∃ c, BaseSteps (startOfSubject
      (DenSubject.core (.letImmutable name ordinary value :
        BCore result before (⟨name, exprType value, false, false, false⟩ :: before)) env)
        rest functions) c ∧
      DenTarget functions rest
        (.normal (DenEnv.ofEnv (Umgebung.erweitere env.toEnv
          ⟨name, exprType value, false, false, false⟩ (value.wert env.toEnv))) :
            Outcome result (⟨name, exprType value, false, false, false⟩ :: before)) c := by
  apply Den.coreNormalSound env (.letImmutable name ordinary value)
    (Umgebung.erweitere env.toEnv ⟨name, exprType value, false, false, false⟩ (value.wert env.toEnv)) rest
  change Option.getD
    (stepCore env.toEnv functions (.letImmutable name ordinary value)
      (BBlock.done : BBlock result (⟨name, exprType value, false, false, false⟩ :: before)
        (⟨name, exprType value, false, false, false⟩ :: before)) rest)
    (mk env.toEnv BCont.nil .running functions) =
    mk (Umgebung.erweitere env.toEnv ⟨name, exprType value, false, false, false⟩ (value.wert env.toEnv))
      (BCont.cons (BFrame.block (BBlock.done :
        BBlock result (⟨name, exprType value, false, false, false⟩ :: before)
          (⟨name, exprType value, false, false, false⟩ :: before))) rest) .running functions
  rfl

/-- A statement whose step is already held at a reason realises the error outcome at its after-scope.
     Holding drops the continuation, so this proof does not depend on `rest`. -/
theorem Den.stmtErrorSound {functions : List BFunction} {before after : Scope}
    {result : Option (Ty .value)} (env : DenEnv before) (stmt : BStmt result before after)
    (kind : Abschluss) (rest : BCont after) (target : BaseConfig)
    (step : BaseStep (startOfSubject (DenSubject.stmt stmt env) rest functions) target)
    (held : target.status = .held kind) :
    ∃ c, BaseSteps (startOfSubject (DenSubject.stmt stmt env) rest functions) c ∧
      DenTarget functions rest (.error kind : Outcome result after) c := by
  refine ⟨target, ?_, ?_⟩
  · exact .tail step .refl
  · constructor
    · exact held
    · cases target with
      | mk env' rest' status' funcs' =>
          dsimp only [BaseConfig.status] at held
          subst status'
          rfl

/-- A memory statement reaches the invalid-value error at its after-scope. -/
theorem Den.memory_statement_sound {functions : List BFunction} {before after : Scope}
    {result : Option (Ty .value)} (form : BMemory result before after)
    (env : DenEnv before) (rest : BCont after) :
    ∃ c, BaseSteps (startOfSubject (DenSubject.stmt (.memory form) env) rest functions) c ∧
      DenTarget functions rest (.error .ungueltigerWert : Outcome result after) c := by
  apply Den.stmtErrorSound env (.memory form) .ungueltigerWert rest
    (mk env.toEnv BCont.nil (.held .ungueltigerWert) functions)
  · unfold BaseStep baseStep stepFrameTotal stepFrame stepBlock stepStmt startOfSubject
    rfl
  · rfl

/-- A concurrency statement reaches the invalid-value error at its after-scope. -/
theorem Den.concurrency_statement_sound {functions : List BFunction} {before after : Scope}
    {result : Option (Ty .value)} (form : BConcurrency result before after)
    (env : DenEnv before) (rest : BCont after) :
    ∃ c, BaseSteps (startOfSubject (DenSubject.stmt (.concurrency form) env) rest functions) c ∧
      DenTarget functions rest (.error .ungueltigerWert : Outcome result after) c := by
  apply Den.stmtErrorSound env (.concurrency form) .ungueltigerWert rest
    (mk env.toEnv BCont.nil (.held .ungueltigerWert) functions)
  · unfold BaseStep baseStep stepFrameTotal stepFrame stepBlock stepStmt startOfSubject
    rfl
  · rfl

/-- An external statement reaches the invalid-value error at its after-scope. -/
theorem Den.external_statement_sound {functions : List BFunction} {before after : Scope}
    {result : Option (Ty .value)} (form : BExternal result before after)
    (env : DenEnv before) (rest : BCont after) :
    ∃ c, BaseSteps (startOfSubject (DenSubject.stmt (.external form) env) rest functions) c ∧
      DenTarget functions rest (.error .ungueltigerWert : Outcome result after) c := by
  apply Den.stmtErrorSound env (.external form) .ungueltigerWert rest
    (mk env.toEnv BCont.nil (.held .ungueltigerWert) functions)
  · unfold BaseStep baseStep stepFrameTotal stepFrame stepBlock stepStmt startOfSubject
    rfl
  · rfl

/-- A security statement reaches the invalid-value error at its after-scope. -/
theorem Den.security_statement_sound {functions : List BFunction} {before after : Scope}
    {result : Option (Ty .value)} (form : BSecurity result before after)
    (env : DenEnv before) (rest : BCont after) :
    ∃ c, BaseSteps (startOfSubject (DenSubject.stmt (.security form) env) rest functions) c ∧
      DenTarget functions rest (.error .ungueltigerWert : Outcome result after) c := by
  apply Den.stmtErrorSound env (.security form) .ungueltigerWert rest
    (mk env.toEnv BCont.nil (.held .ungueltigerWert) functions)
  · unfold BaseStep baseStep stepFrameTotal stepFrame stepBlock stepStmt startOfSubject
    rfl
  · rfl

/-- A mutable binding with a written type reaches its normal outcome. -/
theorem Den.letMutable_sound {functions : List BFunction} {before : Scope}
    {result : Option (Ty .value)} (name : Identifier) (ordinary : ordinaryLocal name)
    (written : WrittenType) (valid : written.valid before) (value : Expr before ty)
    (fits : Fits ty written.type) (env : DenEnv before) (rest : BCont (written.binding name true false :: before)) :
    ∃ c, BaseSteps (startOfSubject
      (DenSubject.core (.letMutable name ordinary written valid value fits :
        BCore result before (written.binding name true false :: before)) env) rest functions) c ∧
      DenTarget functions rest
        (.normal (DenEnv.ofEnv (Umgebung.erweitere env.toEnv (written.binding name true false)
          (Wert.widen (exprType value) written.type fits (value.wert env.toEnv)))) :
            Outcome result (written.binding name true false :: before)) c := by
  apply Den.coreNormalSound env (.letMutable name ordinary written valid value fits)
    (Umgebung.erweitere env.toEnv (written.binding name true false)
      (Wert.widen (exprType value) written.type fits (value.wert env.toEnv))) rest
  change Option.getD
    (stepCore env.toEnv functions (.letMutable name ordinary written valid value fits)
      (BBlock.done : BBlock result (written.binding name true false :: before)
        (written.binding name true false :: before)) rest)
    (mk env.toEnv BCont.nil .running functions) =
    mk (Umgebung.erweitere env.toEnv (written.binding name true false)
      (Wert.widen (exprType value) written.type fits (value.wert env.toEnv)))
      (BCont.cons (BFrame.block (BBlock.done :
        BBlock result (written.binding name true false :: before)
          (written.binding name true false :: before))) rest) .running functions
  rfl

/-- A mutable binding with an inferred type reaches its normal outcome. -/
theorem Den.letMutableValue_sound {functions : List BFunction} {before : Scope}
    {result : Option (Ty .value)} (name : Identifier) (ordinary : ordinaryLocal name)
    (value : Expr before ty) (env : DenEnv before)
    (rest : BCont (⟨name, exprType value, true, false, false⟩ :: before)) :
    ∃ c, BaseSteps (startOfSubject
      (DenSubject.core (.letMutableValue name ordinary value :
        BCore result before (⟨name, exprType value, true, false, false⟩ :: before)) env)
        rest functions) c ∧
      DenTarget functions rest
        (.normal (DenEnv.ofEnv (Umgebung.erweitere env.toEnv
          ⟨name, exprType value, true, false, false⟩ (value.wert env.toEnv))) :
            Outcome result (⟨name, exprType value, true, false, false⟩ :: before)) c := by
  apply Den.coreNormalSound env (.letMutableValue name ordinary value)
    (Umgebung.erweitere env.toEnv ⟨name, exprType value, true, false, false⟩ (value.wert env.toEnv)) rest
  change Option.getD
    (stepCore env.toEnv functions (.letMutableValue name ordinary value)
      (BBlock.done : BBlock result (⟨name, exprType value, true, false, false⟩ :: before)
        (⟨name, exprType value, true, false, false⟩ :: before)) rest)
    (mk env.toEnv BCont.nil .running functions) =
    mk (Umgebung.erweitere env.toEnv ⟨name, exprType value, true, false, false⟩ (value.wert env.toEnv))
      (BCont.cons (BFrame.block (BBlock.done :
        BBlock result (⟨name, exprType value, true, false, false⟩ :: before)
          (⟨name, exprType value, true, false, false⟩ :: before))) rest) .running functions
  rfl

/-- A value return reaches the returned outcome: the return search is already the machine's target. -/
theorem Den.returnValueOk_sound {functions : List BFunction} {before : Scope}
    {result : Option (Ty .value)} (declared : result = some expected) (value : Expr before ty)
    (fits : Fits ty expected) (env : DenEnv before) (safe : exprDividesByZero env.toEnv value = false)
    (rest : BCont before) :
    ∃ c, BaseSteps (startOfSubject
      (DenSubject.core (.returnValue declared value fits : BCore result before before) env)
        rest functions) c ∧
      DenTarget functions rest
        (.returned (some ⟨expected,
          Wert.widen (exprType value) expected fits (value.wert env.toEnv)⟩) : Outcome result before) c := by
  let slot : Option Slot := some ⟨expected,
    Wert.widen (exprType value) expected fits (value.wert env.toEnv)⟩
  apply Den.coreReturnSound env (.returnValue declared value fits) slot env.toEnv rest
    ((seekReturn slot env.toEnv functions
      (restCont (BBlock.done : BBlock result before before) rest)).getD
      (mk env.toEnv BCont.nil (.done slot) functions))
  · change Option.getD
      (stepCore env.toEnv functions (.returnValue declared value fits)
        (BBlock.done : BBlock result before before) rest)
      (mk env.toEnv BCont.nil .running functions) =
      (seekReturn slot env.toEnv functions
        (restCont (BBlock.done : BBlock result before before) rest)).getD
        (mk env.toEnv BCont.nil (.done slot) functions)
    simp only [stepCore, restCont, seekReturn]
  · rfl

/-- A void return reaches the returned-none outcome. -/
theorem Den.returnVoid_sound {functions : List BFunction} {before : Scope}
    {result : Option (Ty .value)} (declared : result = none) (env : DenEnv before)
    (rest : BCont before) :
    ∃ c, BaseSteps (startOfSubject
      (DenSubject.core (.returnVoid declared : BCore result before before) env) rest functions) c ∧
      DenTarget functions rest (.returned none : Outcome result before) c := by
  apply Den.coreReturnSound env (.returnVoid declared) none env.toEnv rest
    ((seekReturn none env.toEnv functions
      (restCont (BBlock.done : BBlock result before before) rest)).getD
      (mk env.toEnv BCont.nil (.done none) functions))
  · change Option.getD
      (stepCore env.toEnv functions (.returnVoid declared)
        (BBlock.done : BBlock result before before) rest)
      (mk env.toEnv BCont.nil .running functions) =
      (seekReturn none env.toEnv functions
        (restCont (BBlock.done : BBlock result before before) rest)).getD
        (mk env.toEnv BCont.nil (.done none) functions)
    simp only [stepCore, restCont, seekReturn]
  · rfl

/-- An option return reaches the returned carrier outcome. -/
theorem Den.returnOption_sound {functions : List BFunction} {before : Scope}
    {result : Option (Ty .value)} (declared : result = some (indexOptionType count))
    (initializer : OptionInitializer before count) (env : DenEnv before) (rest : BCont before) :
    ∃ c, BaseSteps (startOfSubject
      (DenSubject.core (.returnOption declared initializer : BCore result before before) env)
        rest functions) c ∧
      DenTarget functions rest
        (.returned (some ⟨indexOptionType count,
          match initializer with
          | .absent => optionAbsent
          | .present expression fits =>
              optionPresent (Wert.widen (exprType expression) (indexType _) fits
                (expression.wert env.toEnv))⟩) : Outcome result before) c := by
  let carrier :=
    match initializer with
    | .absent => optionAbsent
    | .present expression fits =>
        optionPresent (Wert.widen (exprType expression) (indexType _) fits (expression.wert env.toEnv))
  let slot : Option Slot := some ⟨indexOptionType count, carrier⟩
  apply Den.coreReturnSound env (.returnOption declared initializer) slot env.toEnv rest
    ((seekReturn slot env.toEnv functions
      (restCont (BBlock.done : BBlock result before before) rest)).getD
      (mk env.toEnv BCont.nil (.done slot) functions))
  · change Option.getD
      (stepCore env.toEnv functions (.returnOption declared initializer)
        (BBlock.done : BBlock result before before) rest) _ =
      (seekReturn slot env.toEnv functions
        (restCont (BBlock.done : BBlock result before before) rest)).getD
        (mk env.toEnv BCont.nil (.done slot) functions)
    simp only [stepCore, restCont, seekReturn]
  · rfl

/-- A value return with a zero divisor cannot occur: every typed expression has a nonzero divisor. -/
theorem Den.returnValueError_impossible {functions : List BFunction} {before : Scope}
    {result : Option (Ty .value)} (declared : result = some expected) (value : Expr before ty)
    (fits : Fits ty expected) (env : DenEnv before)
    (zero : exprDividesByZero env.toEnv value = true) : False := by
  have safe := exprDividesByZero_false env.toEnv value
  rw [safe] at zero
  cases zero

end Gabbro.Core.Base.Den

end
