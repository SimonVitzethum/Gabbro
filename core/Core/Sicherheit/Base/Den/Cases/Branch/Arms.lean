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
    DenSoundTop (functions := functions)
      (Den.armsExhausted (result := result) (before := before) (allow := allow)
        index payload env) := by
  intro rest
  refine ⟨halt env.toEnv rest functions .ungueltigerWert, ?_, ?_⟩
  · change BaseSteps (match runVariantArms index payload env.toEnv functions rest .running
      (.done : BVariantArms result before allow [] []) with
      | some next => next
      | none => halt env.toEnv rest functions .ungueltigerWert)
      (halt env.toEnv rest functions .ungueltigerWert)
    simp only [runVariantArms]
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
    DenSoundTop (functions := functions)
      (Den.nullaryHere (functions := functions) (index := index) (payload := payload)
        (result := result) (before := before) (allow := allow) (labels := labels) (payloads := payloads)
        label caseName body restArms env outcome here eval) := by
  intro rest
  have hstart : startOfSubject
      (DenSubject.arms index payload (.nullary label caseName body restArms) env) rest functions =
      startOfSubject (DenSubject.braced body env) rest functions := by
    change (match runVariantArms index payload env.toEnv functions rest .running
      (.nullary label caseName body restArms) with
      | some next => next
      | none => halt env.toEnv rest functions .ungueltigerWert) =
      startOfSubject (DenSubject.braced body env) rest functions
    simp only [runVariantArms]
    rw [here]
    rfl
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
    DenSoundTop (functions := functions)
      (Den.nullaryLater (functions := functions) (index := index) (payload := payload)
        (result := result) (before := before) (allow := allow) (labels := labels) (payloads := payloads)
        label caseName body restArms env outcome later eval) := by
  intro rest
  have hstart : startOfSubject
      (DenSubject.arms index payload (.nullary label caseName body restArms) env) rest functions =
      startOfSubject (DenSubject.arms (index - 1) payload restArms env) rest functions := by
    change (match runVariantArms index payload env.toEnv functions rest .running
      (.nullary label caseName body restArms) with
      | some next => next
      | none => halt env.toEnv rest functions .ungueltigerWert) =
      (match runVariantArms (index - 1) payload env.toEnv functions rest .running restArms with
        | some next => next
        | none => halt env.toEnv rest functions .ungueltigerWert)
    simp only [runVariantArms]
    rw [if_neg later]
  rfl
  rw [hstart]
  exact ih rest

/-- The selected payload arm binds its value in the arm body and shrinks the body's outcome. -/
theorem denSound_payloadHere_of_noReturn {functions : List BFunction} {result : Option (Ty .value)}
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
    (hnret : ¬ ∃ v, inner = .returned v)
    (ih : DenSoundTop evalBody) :
    DenSoundTop (functions := functions)
      (Den.payloadHere (functions := functions) (index := index) (payload := payload)
        (result := result) (before := before) (allow := allow) (labels := labels)
        (payloads := payloads) (armType := armType)
        label binder ordinary body restArms env value outcome here
        selected typeEq inner evalBody shrink) := by
  intro rest
  let binding := payloadBinding binder armType
  let restBraced : BCont (binding :: before) :=
    BCont.cons (BFrame.braced [binding] (by rfl)) rest
  have hstart : startOfSubject
      (DenSubject.arms index payload (.payload label binder ordinary body restArms) env) rest functions =
      startOfSubject (DenSubject.braced body
        (DenEnv.ofEnv (Umgebung.erweitere env.toEnv binding
          (cast (congrArg Wert typeEq) value.2)))) restBraced functions := by
    change (match runVariantArms index payload env.toEnv functions rest .running
      (.payload (type := armType) label binder ordinary body restArms) with
      | some next => next
      | none => halt env.toEnv rest functions .ungueltigerWert) =
      startOfSubject (DenSubject.braced body
        (DenEnv.ofEnv (Umgebung.erweitere env.toEnv binding
          (cast (congrArg Wert typeEq) value.2)))) restBraced functions
    simp only [runVariantArms]
    rw [here, selected]
    rw [dif_pos typeEq]
    rw [startOfSubject_braced]
    simp only [binding, restBraced, restCont, Option.getD]
  rw [hstart]
  rcases ih restBraced with ⟨c, run, target⟩
  rcases DenTarget.top_bracedFrame [binding] rfl rest inner hnret target with ⟨c', run', target'⟩
  rw [shrink]
  exact ⟨c', BaseSteps.trans run run', target'⟩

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
    DenSoundTop (functions := functions)
      (Den.payloadLater (functions := functions) (index := index) (payload := payload)
        (result := result) (before := before) (allow := allow) (labels := labels)
        (payloads := payloads) (armType := armType)
        label binder ordinary body restArms env outcome later eval) := by
  intro rest
  have hstart : startOfSubject
      (DenSubject.arms index payload (.payload label binder ordinary body restArms) env) rest functions =
      startOfSubject (DenSubject.arms (index - 1) payload restArms env) rest functions := by
    change (match runVariantArms index payload env.toEnv functions rest .running
      (.payload (type := armType) label binder ordinary body restArms) with
      | some next => next
      | none => halt env.toEnv rest functions .ungueltigerWert) =
      (match runVariantArms (index - 1) payload env.toEnv functions rest .running restArms with
        | some next => next
        | none => halt env.toEnv rest functions .ungueltigerWert)
    simp only [runVariantArms]
    rw [if_neg later]
  rfl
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
    DenSoundTop (functions := functions)
      (Den.wildcard (functions := functions) (index := index) (payload := payload)
        (result := result) (before := before) (allow := allow) (labels := labels)
        (payloads := payloads) body nonempty shape env outcome eval) := by
  intro rest
  have hstart : startOfSubject
      (DenSubject.arms index payload (.wildcard body nonempty shape) env) rest functions =
      startOfSubject (DenSubject.braced body env) rest functions := by
    change (match runVariantArms index payload env.toEnv functions rest .running
      (.wildcard body nonempty shape) with
      | some next => next
      | none => halt env.toEnv rest functions .ungueltigerWert) =
      startOfSubject (DenSubject.braced body env) rest functions
    simp only [runVariantArms]
    rw [startOfSubject_braced]
    rfl
  rw [hstart]
  exact ih rest

end Gabbro.Core.Base.Den

end
