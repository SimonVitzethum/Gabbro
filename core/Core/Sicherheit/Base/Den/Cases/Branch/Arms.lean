module

public import Core.Sicherheit.Base.Den.Cases.Branch.Compose

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- An exhausted arm list halts at the invalid-value reason; the held configuration is terminal. -/
theorem denSound_armsExhausted {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {allow : Bool} {labels : List Identifier}
    {payloads : List (Option (Ty .value))}
    (index : Nat) (payload : Option DenValue) (env : DenEnv before) :
    ∀ rest : BCont before,
      ∃ c, BaseSteps (startOfSubject
        (DenSubject.arms index payload (.done : BVariantArms result before allow [] []) env)
        rest functions) c ∧ DenTarget functions rest
          (Outcome.top (.error .ungueltigerWert : Outcome result before)) c := by
  intro rest
  refine ⟨halt env.toEnv rest functions .ungueltigerWert, ?_, ?_⟩
  · change BaseSteps (match runVariantArms index payload env.toEnv functions rest .running
      (.done : BVariantArms result before allow [] []) with
      | some next => next
      | none => halt env.toEnv rest functions .ungueltigerWert)
      (halt env.toEnv rest functions .ungueltigerWert)
    simp only [runVariantArms]
    exact .refl
  · exact ⟨rfl, rfl⟩

/-- The selected nullary arm enters exactly the arm body below the given continuation. -/
theorem denSound_nullaryHere {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {allow : Bool} {labels : List Identifier}
    {payloads : List (Option (Ty .value))}
    (index : Nat) (payload : Option DenValue) (label : Identifier)
    (caseName : label.val ≠ ['_']) (body : BBraced result before)
    (restArms : BVariantArms result before true labels payloads) (env : DenEnv before)
    (outcome : Outcome result before) (here : index = 0)
    (eval : Den functions (DenSubject.braced body env) outcome)
    (ih : DenSoundTop eval) :
    ∀ rest : BCont before,
      ∃ c, BaseSteps (startOfSubject
        (DenSubject.arms index payload (.nullary (allowWildcard := allow) label caseName body restArms) env)
        rest functions) c ∧ DenTarget functions rest (Outcome.top outcome) c := by
  intro rest
  have hstart : startOfSubject
      (DenSubject.arms index payload (.nullary (allowWildcard := allow) label caseName body restArms) env) rest functions =
      startOfSubject (DenSubject.braced body env) rest functions := by
    change (match runVariantArms index payload env.toEnv functions rest .running
      (.nullary (allowWildcard := allow) label caseName body restArms) with
      | some next => next
      | none => halt env.toEnv rest functions .ungueltigerWert) =
      startOfSubject (DenSubject.braced body env) rest functions
    simp only [runVariantArms]
    rw [if_pos here]
    cases body with
    | braces block =>
        rw [startOfSubject_braced]
        simp only [enterBraced]
  rw [hstart]
  exact ih rest

/-- A later nullary arm decrements the tag and re-enters the remaining arms. -/
theorem denSound_nullaryLater {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {allow : Bool} {labels : List Identifier}
    {payloads : List (Option (Ty .value))}
    (index : Nat) (payload : Option DenValue) (label : Identifier)
    (caseName : label.val ≠ ['_']) (body : BBraced result before)
    (restArms : BVariantArms result before true labels payloads) (env : DenEnv before)
    (outcome : Outcome result before) (later : index ≠ 0)
    (eval : Den functions (DenSubject.arms (index - 1) payload restArms env) outcome)
    (ih : DenSoundTop eval) :
    ∀ rest : BCont before,
      ∃ c, BaseSteps (startOfSubject
        (DenSubject.arms index payload (.nullary (allowWildcard := allow) label caseName body restArms) env)
        rest functions) c ∧ DenTarget functions rest (Outcome.top outcome) c := by
  intro rest
  have hstart : startOfSubject
      (DenSubject.arms index payload (.nullary (allowWildcard := allow) label caseName body restArms) env) rest functions =
      startOfSubject (DenSubject.arms (index - 1) payload restArms env) rest functions := by
    change (match runVariantArms index payload env.toEnv functions rest .running
      (.nullary (allowWildcard := allow) label caseName body restArms) with
      | some next => next
      | none => halt env.toEnv rest functions .ungueltigerWert) =
      (match runVariantArms (index - 1) payload env.toEnv functions rest .running restArms with
        | some next => next
        | none => halt env.toEnv rest functions .ungueltigerWert)
    simp only [runVariantArms]
    rw [if_neg later]
  rw [hstart]
  exact ih rest

/-- A later payload arm decrements the tag and re-enters the remaining arms. -/
theorem denSound_payloadLater {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {allow : Bool} {labels : List Identifier}
    {payloads : List (Option (Ty .value))}
    (index : Nat) (payload : Option DenValue) (label binder : Identifier)
    (ordinary : ordinaryLocal binder) (armType : Ty .value)
    (body : BBraced result (payloadBinding binder armType :: before))
    (restArms : BVariantArms result before true labels payloads) (env : DenEnv before)
    (outcome : Outcome result before) (later : index ≠ 0)
    (eval : Den functions (DenSubject.arms (index - 1) payload restArms env) outcome)
    (ih : DenSoundTop eval) :
    ∀ rest : BCont before,
      ∃ c, BaseSteps (startOfSubject
        (DenSubject.arms index payload (.payload (allowWildcard := allow) label binder ordinary body restArms) env)
        rest functions) c ∧ DenTarget functions rest (Outcome.top outcome) c := by
  intro rest
  have hstart : startOfSubject
      (DenSubject.arms index payload (.payload (allowWildcard := allow) label binder ordinary body restArms) env) rest functions =
      startOfSubject (DenSubject.arms (index - 1) payload restArms env) rest functions := by
    change (match runVariantArms index payload env.toEnv functions rest .running
      (.payload (allowWildcard := allow) (type := armType) label binder ordinary body restArms) with
      | some next => next
      | none => halt env.toEnv rest functions .ungueltigerWert) =
      (match runVariantArms (index - 1) payload env.toEnv functions rest .running restArms with
        | some next => next
        | none => halt env.toEnv rest functions .ungueltigerWert)
    simp only [runVariantArms]
    rw [if_neg later]
  rw [hstart]
  exact ih rest

/-- A wildcard covers all remaining tags and runs its body at the outer scope. -/
theorem denSound_wildcard {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {allow : Bool} {labels : List Identifier}
    {payloads : List (Option (Ty .value))}
    (index : Nat) (payload : Option DenValue) (body : BBraced result before)
    (nonempty : labels ≠ []) (shape : labels.length = payloads.length) (env : DenEnv before)
    (outcome : Outcome result before)
    (eval : Den functions (DenSubject.braced body env) outcome)
    (ih : DenSoundTop eval) :
    ∀ rest : BCont before,
      ∃ c, BaseSteps (startOfSubject
        (DenSubject.arms (allow := true) index payload (.wildcard body nonempty shape) env)
        rest functions) c ∧ DenTarget functions rest (Outcome.top outcome) c := by
  intro rest
  have hstart : startOfSubject
      (DenSubject.arms (allow := true) index payload (.wildcard body nonempty shape) env) rest functions =
      startOfSubject (DenSubject.braced body env) rest functions := by
    change (match runVariantArms index payload env.toEnv functions rest .running
      (.wildcard body nonempty shape) with
      | some next => next
      | none => halt env.toEnv rest functions .ungueltigerWert) =
      startOfSubject (DenSubject.braced body env) rest functions
    simp only [runVariantArms]
    cases body with
    | braces block =>
        rw [startOfSubject_braced]
        simp only [enterBraced]
  rw [hstart]
  exact ih rest


/-- The selected payload arm binds its value, shrinks the arm outcome, and transports a returned
     outcome through the scope-exit frame; the other outcomes use the ordinary shrink transport. -/
theorem denSound_payloadHere {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {allow : Bool} {labels : List Identifier}
    {payloads : List (Option (Ty .value))}
    (index : Nat) (payload : Option DenValue) (label binder : Identifier)
    (ordinary : ordinaryLocal binder) (armType : Ty .value)
    (body : BBraced result (payloadBinding binder armType :: before))
    (restArms : BVariantArms result before true labels payloads) (env : DenEnv before)
    (value : DenValue) (outcome : Outcome result before) (here : index = 0)
    (selected : payload = some value) (typeEq : value.1 = armType)
    (inner : Outcome result (payloadBinding binder armType :: before))
    (evalBody : Den functions (DenSubject.braced body
      (DenEnv.ofEnv (Umgebung.erweitere env.toEnv (payloadBinding binder armType)
        (cast (congrArg Wert typeEq) value.2)))) inner)
    (shrink : outcome = Outcome.shrink [payloadBinding binder armType] rfl inner)
    (ih : DenSoundTop evalBody) :
    ∀ rest : BCont before,
      ∃ c, BaseSteps (startOfSubject
        (DenSubject.arms index payload
          (.payload (allowWildcard := allow) label binder ordinary body restArms) env)
        rest functions) c ∧ DenTarget functions rest (Outcome.top outcome) c := by
  intro rest
  let binding : Binding := payloadBinding binder armType
  let restBraced : BCont (binding :: before) :=
    BCont.cons (BFrame.braced [binding] (by rfl)) rest
  have hstart : startOfSubject
      (DenSubject.arms index payload
        (.payload (allowWildcard := allow) label binder ordinary body restArms) env) rest functions =
      startOfSubject (DenSubject.braced body
        (DenEnv.ofEnv (Umgebung.erweitere env.toEnv binding
          (cast (congrArg Wert typeEq) value.2)))) restBraced functions := by
    subst index
    change (match runVariantArms 0 payload env.toEnv functions rest .running
      (.payload (allowWildcard := allow) (type := armType) label binder ordinary body restArms) with
      | some next => next
      | none => halt env.toEnv rest functions .ungueltigerWert) =
      startOfSubject (DenSubject.braced body
        (DenEnv.ofEnv (Umgebung.erweitere env.toEnv binding
          (cast (congrArg Wert typeEq) value.2)))) restBraced functions
    rw [selected]
    cases value with
    | mk ty val =>
        simp only [runVariantArms, Option.some.injEq]
        rw [dif_pos typeEq]
        cases body with
        | braces block =>
            rw [startOfSubject_braced]
            simp only [enterBraced, binding, restBraced]
            congr
  rw [hstart]
  rcases ih restBraced with ⟨c, run, target⟩
  cases hinner : inner with
  | returned val =>
      rcases DenTarget.top_bracedFrame_returned [binding] rfl rest val (by
        simpa only [hinner, DenSubject.scope, DenSubject.result, List.singleton_append,
          restBraced, binding] using target) with ⟨c', run', target'⟩
      refine ⟨c', BaseSteps.trans run run', ?_⟩
      rw [shrink]
      simpa only [hinner, Outcome.shrink] using target'
  | normal envInner =>
      have hnret : ¬ ∃ v, inner = .returned v := by
        intro h; rcases h with ⟨v, hv⟩; rw [hinner] at hv; cases hv
      rcases DenTarget.top_bracedFrame [binding] rfl rest inner hnret target with ⟨c', run', target'⟩
      rw [shrink]
      exact ⟨c', BaseSteps.trans run run', target'⟩
  | broke label pack =>
      have hnret : ¬ ∃ v, inner = .returned v := by
        intro h; rcases h with ⟨v, hv⟩; rw [hinner] at hv; cases hv
      rcases DenTarget.top_bracedFrame [binding] rfl rest inner hnret target with ⟨c', run', target'⟩
      rw [shrink]
      exact ⟨c', BaseSteps.trans run run', target'⟩
  | error kind =>
      have hnret : ¬ ∃ v, inner = .returned v := by
        intro h; rcases h with ⟨v, hv⟩; rw [hinner] at hv; cases hv
      rcases DenTarget.top_bracedFrame [binding] rfl rest inner hnret target with ⟨c', run', target'⟩
      rw [shrink]
      exact ⟨c', BaseSteps.trans run run', target'⟩

end Gabbro.Core.Base.Den

end
