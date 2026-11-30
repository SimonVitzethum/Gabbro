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

/-- A present option enters its some branch with the payload bound and shrinks the branch outcome.
     The return case of the inner outcome needs a call frame in the continuation to erase the new
     binding from the witness environment, so it is kept as a separate open obligation. -/
theorem denSound_optionSome {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {count : Nat} (value : Expr before (indexOptionType count))
    (binder : Identifier) (ordinary : ordinaryLocal binder)
    (someBranch : BBraced result (⟨binder, indexType count, false, false, false⟩ :: before))
    (noneBranch : BBraced result before) (env : DenEnv before)
    (payload : Wert (indexType count))
    (selected : optionPayload (value.wert env.toEnv) = some payload)
    (outcome : Outcome result before)
    (inner : Outcome result (⟨binder, indexType count, false, false, false⟩ :: before))
    (evalBody : Den functions (DenSubject.braced someBranch
      (DenEnv.ofEnv (Umgebung.erweitere env.toEnv
        ⟨binder, indexType count, false, false, false⟩ payload))) inner)
    (shrink : outcome = Outcome.shrink
      [⟨binder, indexType count, false, false, false⟩] rfl inner)
    (ih : DenSoundTop evalBody) :
    ∀ rest : BCont before,
      ∃ c, BaseSteps (startOfSubject
        (DenSubject.core (.optionMatch value binder ordinary someBranch noneBranch) env)
        rest functions) c ∧ DenTarget functions rest (Outcome.top outcome) c := by
  intro rest
  let binding : Binding := ⟨binder, indexType count, false, false, false⟩
  let restBraced : BCont (binding :: before) :=
    BCont.cons (BFrame.braced [binding] (by rfl))
      (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest)
  have hstart : startOfSubject
      (DenSubject.core (.optionMatch value binder ordinary someBranch noneBranch) env)
      rest functions =
      startOfSubject (DenSubject.braced someBranch
        (DenEnv.ofEnv (Umgebung.erweitere env.toEnv binding payload))) restBraced functions := by
    change Option.getD (stepCore env.toEnv functions
      (.optionMatch value binder ordinary someBranch noneBranch)
      (BBlock.done : BBlock result before before) rest)
      (mk env.toEnv BCont.nil .running functions) =
      startOfSubject (DenSubject.braced someBranch
        (DenEnv.ofEnv (Umgebung.erweitere env.toEnv binding payload))) restBraced functions
    simp only [stepCore]
    rw [selected]
    cases someBranch with
    | braces block =>
        rw [startOfSubject_braced]
        simp only [enterBraced, restBraced, binding, optionBinder, Option.getD]
        congr
  rw [hstart]
  rcases ih restBraced with ⟨c, run, target⟩
  cases hinner : inner with
  | returned val =>
      rcases DenTarget.top_shrinkFrame_returned [binding] rfl rest val (by
        simpa only [hinner, DenSubject.scope, DenSubject.result, List.singleton_append, restBraced, binding] using target) with ⟨c', run', target'⟩
      refine ⟨c', BaseSteps.trans run run', ?_⟩
      rw [shrink]
      simpa only [hinner, Outcome.shrink] using target'
  | normal envInner =>
      have hnret : ¬ ∃ v, inner = .returned v := by
        intro h; rcases h with ⟨v, hv⟩; rw [hinner] at hv; cases hv
      rcases DenTarget.top_shrinkFrame [binding] rfl rest inner hnret target with ⟨c', run', target'⟩
      rw [shrink]
      exact ⟨c', BaseSteps.trans run run', target'⟩
  | broke label pack =>
      have hnret : ¬ ∃ v, inner = .returned v := by
        intro h; rcases h with ⟨v, hv⟩; rw [hinner] at hv; cases hv
      rcases DenTarget.top_shrinkFrame [binding] rfl rest inner hnret target with ⟨c', run', target'⟩
      rw [shrink]
      exact ⟨c', BaseSteps.trans run run', target'⟩
  | error kind =>
      have hnret : ¬ ∃ v, inner = .returned v := by
        intro h; rcases h with ⟨v, hv⟩; rw [hinner] at hv; cases hv
      rcases DenTarget.top_shrinkFrame [binding] rfl rest inner hnret target with ⟨c', run', target'⟩
      rw [shrink]
      exact ⟨c', BaseSteps.trans run run', target'⟩

end Gabbro.Core.Base.Den

end
