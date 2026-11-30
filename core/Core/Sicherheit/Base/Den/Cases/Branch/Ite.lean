module

public import Core.Sicherheit.Base.Den.Cases.Branch.Compose

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- A true `if` runs its yes branch; the operational start is exactly that branch's start below a
     trailing done block, so the branch induction hypothesis transports unchanged. -/
theorem denSound_iteTrue {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} (condition : Expr before .bool) (yes no : BBraced result before)
    (env : DenEnv before) (outcome : Outcome result before)
    (holds : exprBool env.toEnv condition = true)
    (eval : Den functions (DenSubject.braced yes env) outcome)
    (ih : DenSoundTop eval) :
    DenSoundTop (Den.iteTrue condition yes no env outcome holds eval) := by
  intro rest
  let restInner : BCont before :=
    BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest
  have hstart : startOfSubject (DenSubject.core (.ite condition yes no) env) rest functions =
      startOfSubject (DenSubject.braced yes env) restInner functions := by
    change Option.getD
      (stepCore env.toEnv functions (.ite condition yes no)
        (BBlock.done : BBlock result before before) rest)
      (mk env.toEnv BCont.nil .running functions) =
      startOfSubject (DenSubject.braced yes env) restInner functions
    simp only [stepCore]
    rw [if_pos holds]
    cases yes with
    | braces yesBlock =>
        rw [startOfSubject_braced]
        simp only [enterBraced, restCont, restInner, Option.getD]
        rfl
  rw [hstart]
  rcases ih restInner with ⟨c, run, target⟩
  rcases DenTarget.top_popDone outcome rest target with ⟨c', run', target'⟩
  exact ⟨c', BaseSteps.trans run run', target'⟩

/-- A false `if` runs its no branch by the same transport. -/
theorem denSound_iteFalse {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} (condition : Expr before .bool) (yes no : BBraced result before)
    (env : DenEnv before) (outcome : Outcome result before)
    (holds : exprBool env.toEnv condition = false)
    (eval : Den functions (DenSubject.braced no env) outcome)
    (ih : DenSoundTop eval) :
    DenSoundTop (Den.iteFalse condition yes no env outcome holds eval) := by
  intro rest
  let restInner : BCont before :=
    BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest
  have hstart : startOfSubject (DenSubject.core (.ite condition yes no) env) rest functions =
      startOfSubject (DenSubject.braced no env) restInner functions := by
    change Option.getD
      (stepCore env.toEnv functions (.ite condition yes no)
        (BBlock.done : BBlock result before before) rest)
      (mk env.toEnv BCont.nil .running functions) =
      startOfSubject (DenSubject.braced no env) restInner functions
    simp only [stepCore]
    have hn : ¬ exprBool env.toEnv condition = true := by
      rw [holds]
      decide
    rw [if_neg hn]
    cases no with
    | braces noBlock =>
        rw [startOfSubject_braced]
        simp only [enterBraced, restCont, restInner, Option.getD]
        rfl
  rw [hstart]
  rcases ih restInner with ⟨c, run, target⟩
  rcases DenTarget.top_popDone outcome rest target with ⟨c', run', target'⟩
  exact ⟨c', BaseSteps.trans run run', target'⟩

end Gabbro.Core.Base.Den

end
