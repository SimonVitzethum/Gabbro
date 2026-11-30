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

end Gabbro.Core.Base.Den

end
