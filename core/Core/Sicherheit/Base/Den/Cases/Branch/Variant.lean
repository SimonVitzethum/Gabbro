module

public import Core.Sicherheit.Base.Den.Cases.Branch.Compose

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- A divisive variant expression halts before any arm runs; the held configuration realises the
     invalid-value error independently of the continuation. -/
theorem denSound_variantZero {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {name : List Char} {labels : List Identifier}
    {payloads : List (Option (Ty .value))}
    (value : Expr before (variantValueType name labels payloads))
    (arms : BVariantArms result before false labels payloads) (env : DenEnv before)
    (zero : exprDividesByZero env.toEnv value = true) :
    DenSoundTop (functions := functions) (Den.variantZero value arms env zero) := by
  intro rest
  apply Den.coreErrorSound env (.variantMatch value arms) .ungueltigerWert rest
    (halt env.toEnv (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest)
      functions .ungueltigerWert)
  · change Option.getD
      (stepCore env.toEnv functions (.variantMatch value arms)
        (BBlock.done : BBlock result before before) rest)
      (mk env.toEnv BCont.nil .running functions) =
      halt env.toEnv (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest)
        functions .ungueltigerWert
    simp only [stepCore]
    rw [zero]
    rfl
  · rfl

/-- A safe variant expression enters exactly the selected arm below a trailing done block, so the
     arm induction hypothesis transports unchanged. -/
theorem denSound_variantOk {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {name : List Char} {labels : List Identifier}
    {payloads : List (Option (Ty .value))}
    (value : Expr before (variantValueType name labels payloads))
    (arms : BVariantArms result before false labels payloads) (env : DenEnv before)
    (outcome : Outcome result before) (safe : exprDividesByZero env.toEnv value = false)
    (eval : Den functions
      (DenSubject.arms (denVariantSelection env.toEnv value).1
        (denVariantSelection env.toEnv value).2 arms env) outcome)
    (ih : DenSoundTop eval) :
    DenSoundTop (Den.variantOk value arms env outcome safe eval) := by
  intro rest
  let restInner : BCont before :=
    BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest
  let selected := denVariantSelection env.toEnv value
  have hstart : startOfSubject (DenSubject.core (.variantMatch value arms) env) rest functions =
      startOfSubject (DenSubject.arms selected.1 selected.2 arms env) restInner functions := by
    change Option.getD
      (stepCore env.toEnv functions (.variantMatch value arms)
        (BBlock.done : BBlock result before before) rest)
      (mk env.toEnv BCont.nil .running functions) =
      (match runVariantArms selected.1 selected.2 env.toEnv functions restInner .running arms with
        | some next => next
        | none => halt env.toEnv restInner functions .ungueltigerWert)
    have hfalse : ¬ exprDividesByZero env.toEnv value = true := by
      rw [safe]
      decide
    simp only [stepCore, startOfSubject]
    rw [if_neg hfalse]
    change (match runVariantArms selected.1 selected.2 env.toEnv functions
              (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest)
              .running arms with
            | some next => some next
            | none => some (halt env.toEnv
                (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest)
                functions .ungueltigerWert)).getD
              (mk env.toEnv BCont.nil .running functions) =
      (match runVariantArms selected.1 selected.2 env.toEnv functions restInner .running arms with
        | some next => next
        | none => halt env.toEnv restInner functions .ungueltigerWert)
    generalize hR : runVariantArms selected.1 selected.2 env.toEnv functions restInner .running arms = o
    cases o with
    | none => simp only [Option.getD, restInner]
    | some next => simp only [Option.getD, restInner]
  rw [hstart]
  rcases ih restInner with ⟨c, run, target⟩
  rcases DenTarget.top_popDone outcome rest target with ⟨c', run', target'⟩
  exact ⟨c', BaseSteps.trans run run', target'⟩

end Gabbro.Core.Base.Den

end
