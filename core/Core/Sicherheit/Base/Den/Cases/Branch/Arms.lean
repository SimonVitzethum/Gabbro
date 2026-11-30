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

end Gabbro.Core.Base.Den

end
