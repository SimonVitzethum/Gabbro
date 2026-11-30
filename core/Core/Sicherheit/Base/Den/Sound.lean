module

public import Core.Sicherheit.Base.Den.SoundSteps

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- Denotational soundness below an arbitrary continuation: running the subject's operational
    counterpart below `rest` reaches a configuration that realises the top-level denotational
    outcome. An unmatched break is normalised to an overflow error, exactly as the machine reports
    it at the top of a run. -/
def DenSound {functions : List BFunction} {subject : DenSubject}
    {out : Outcome subject.result subject.scope} (_ : Den functions subject out) : Prop :=
  ∀ rest : BCont subject.scope,
    ∃ c, BaseSteps (startOfSubject subject rest functions) c ∧
      DenTarget functions rest (Outcome.top out) c

/-- One deterministic step is a counted run. -/
theorem BaseStep.steps (h : BaseStep a b) : BaseSteps a b := .tail h .refl

/-- Prepend a deterministic step to an existing run. -/
theorem BaseStep.steps_trans (h : BaseStep a b) (run : BaseSteps b c) : BaseSteps a c :=
  .tail h run

theorem seekReturn_isSome {cScope rScope : Scope} (slot : Option Slot) (env : Umgebung cScope)
    (functions : List BFunction) (cont : BCont rScope) :
    ∃ c, seekReturn slot env functions cont = some c := by
  cases cont with
  | nil => exact ⟨mk env BCont.nil (.done slot) functions, rfl⟩
  | cons frame rest =>
      have ih := seekReturn_isSome slot env functions rest
      cases frame with
      | callReturnVoid callerEnv callerRest =>
          exact ⟨mk callerEnv callerRest .running functions, rfl⟩
      | callReturnBind callerEnv binding tailBlock outerRest =>
          cases slot with
          | none =>
              refine ⟨halt callerEnv BCont.nil functions .ungueltigerWert, ?_⟩
              simp only [seekReturn]
          | some val =>
              rcases val with ⟨ty, value⟩
              by_cases h : ty = binding.type
              · refine ⟨(advance (Umgebung.erweitere callerEnv binding (cast (congrArg Wert h) value))
                    tailBlock outerRest .running functions).getD
                    (mk callerEnv BCont.nil .running functions), ?_⟩
                simp only [seekReturn, dif_pos h, advance, Option.getD]
              · refine ⟨halt callerEnv BCont.nil functions .ungueltigerWert, ?_⟩
                simp only [seekReturn, dif_neg h]
      | block current => simpa only [seekReturn] using ih
      | braced bindings identity => simpa only [seekReturn] using ih
      | loop condition measure body remaining => simpa only [seekReturn] using ih
      | forLoop binding rlo rhi start stop current typeEq startLower stopUpper fromStart body =>
          simpa only [seekReturn] using ih
      | foreverLoop body => simpa only [seekReturn] using ih
      | breakMark label loopEnv => simpa only [seekReturn] using ih
termination_by sizeOf cont

/-- A return search skips a block frame by definition. -/
theorem seekReturn_block_option {cScope after inner : Scope} {result : Option (Ty .value)}
    (slot : Option Slot) (env : Umgebung cScope) (functions : List BFunction)
    (block : BBlock result inner after) (rest : BCont after) :
    seekReturn slot env functions (BCont.cons (BFrame.block block) rest) =
      seekReturn slot env functions rest := by rfl

/-- A break search skips a block frame by definition. -/
theorem seekBreak_block_option {scope after : Scope} {result : Option (Ty .value)}
    (label : Identifier) (functions : List BFunction)
    (block : BBlock result after scope) (rest : BCont scope) :
    seekBreak label functions (BCont.cons (BFrame.block block) rest) =
      seekBreak label functions rest := by rfl

end Gabbro.Core.Base.Den

end
