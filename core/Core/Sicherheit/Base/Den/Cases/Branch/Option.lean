module

public import Core.Sicherheit.Base.Den.Cases.Branch.Compose

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- An absent option enters the none branch below a trailing done block; the branch induction
     hypothesis transports unchanged. -/
theorem denSound_optionNone {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {count : Nat} (value : Expr before (indexOptionType count))
    (binder : Identifier) (ordinary : ordinaryLocal binder)
    (someBranch : BBraced result (⟨binder, indexType count, false, false, false⟩ :: before))
    (noneBranch : BBraced result before) (env : DenEnv before)
    (outcome : Outcome result before)
    (selected : optionPayload (value.wert env.toEnv) = none)
    (eval : Den functions (DenSubject.braced noneBranch env) outcome)
    (ih : DenSoundTop eval) :
    ∀ rest : BCont before,
      ∃ c, BaseSteps (startOfSubject
        (DenSubject.core (.optionMatch value binder ordinary someBranch noneBranch) env)
        rest functions) c ∧ DenTarget functions rest (Outcome.top outcome) c := by
  intro rest
  let restInner : BCont before :=
    BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest
  have hstart : startOfSubject
      (DenSubject.core (.optionMatch value binder ordinary someBranch noneBranch) env)
      rest functions = startOfSubject (DenSubject.braced noneBranch env) restInner functions := by
    change Option.getD
      (stepCore env.toEnv functions (.optionMatch value binder ordinary someBranch noneBranch)
        (BBlock.done : BBlock result before before) rest)
      (mk env.toEnv BCont.nil .running functions) =
      startOfSubject (DenSubject.braced noneBranch env) restInner functions
    simp only [stepCore]
    rw [selected]
    cases noneBranch with
    | braces block =>
        rw [startOfSubject_braced]
        simp only [enterBraced, restCont, restInner, Option.getD]
  rw [hstart]
  rcases ih restInner with ⟨c, run, target⟩
  rcases DenTarget.top_popDone outcome rest target with ⟨c', run', target'⟩
  exact ⟨c', BaseSteps.trans run run', target'⟩

end Gabbro.Core.Base.Den

end
