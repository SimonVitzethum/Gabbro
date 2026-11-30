module

public import Core.Sicherheit.Base.Den.Sound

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
    unfold mid final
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

end Gabbro.Core.Base.Den

end
