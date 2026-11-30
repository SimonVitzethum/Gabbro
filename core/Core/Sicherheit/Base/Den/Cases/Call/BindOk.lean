module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl


/-- A successful break search returns the loop environment captured at the matching mark, at the
    scope of the searched continuation. -/
theorem seekBreak_found_env {functions : List BFunction} (label : Identifier) :
    ∀ {scope : Scope} (rest : BCont scope) {next : BaseConfig},
      seekBreak label functions rest = some next →
      ∃ env : Umgebung scope, ∃ outer : BCont scope, next = mk env outer .running functions
  | .nil, next, found => by
      simp only [seekBreak] at found
      cases found
  | .cons frame outer, next, found => by
      cases frame with
      | breakMark foundLabel loopEnv =>
          by_cases same : foundLabel.val == label.val
          · simp only [seekBreak, same, Option.some.injEq] at found
            subst next
            exact ⟨loopEnv, outer, rfl⟩
          · simp only [seekBreak, same] at found
            exact seekBreak_found_env label outer found
      | block _ =>
          simp only [seekBreak] at found
          exact seekBreak_found_env label outer found
      | braced _ _ =>
          simp only [seekBreak] at found
          exact seekBreak_found_env label outer found
      | loop _ _ _ _ =>
          simp only [seekBreak] at found
          exact seekBreak_found_env label outer found
      | forLoop _ _ _ _ _ _ _ _ _ _ =>
          simp only [seekBreak] at found
          exact seekBreak_found_env label outer found
      | foreverLoop _ =>
          simp only [seekBreak] at found
          exact seekBreak_found_env label outer found
      | callReturnVoid _ _ =>
          simp only [seekBreak] at found
          exact seekBreak_found_env label outer found
      | callReturnBind _ _ _ _ =>
          simp only [seekBreak] at found
          exact seekBreak_found_env label outer found
termination_by rest => rest

/-- Entering a well-formed binding call places the callee body below the bind-return frame, exactly
    where the braced-body subject starts under that continuation. -/
theorem bindCall_start_eq_braced {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} (name : Identifier)
    (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name) (written : WrittenType)
    (valid : written.valid before) (call : DirectCall before) (env : DenEnv before) (fn : BFunction)
    (calleeEnv : DenEnv fn.parameters.reverse)
    (found : findFunction functions call.name = some fn)
    (bound : bindArgsFor env.toEnv call.args fn.parameters =
      (some calleeEnv.toEnv : Option (Umgebung fn.parameters.reverse))) :
    ∀ rest : BCont (written.binding name false false :: before),
      startOfSubject (DenSubject.core (result := result)
        (.bindCall name ordinary written valid call) env) rest functions =
      startOfSubject (DenSubject.braced fn.body calleeEnv)
        (BCont.cons (.callReturnBind env.toEnv (written.binding name false false)
          (BBlock.done : BBlock result (written.binding name false false :: before)
            (written.binding name false false :: before)) rest)
          (restCont (BBlock.done : BBlock result (written.binding name false false :: before)
            (written.binding name false false :: before)) rest)) functions := by
  intro rest
  cases hbody : fn.body with
  | braces block =>
      unfold startOfSubject
      simp only [stepCore, found, Option.getD, bound, enterBraced, mk, hbody]
      congr


/-- A binding call whose callee stops at an error leaves the caller below the same held reason. -/
theorem denSound_bindOk_error {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} (name : Identifier)
    (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name) (written : WrittenType)
    (valid : written.valid before) (call : DirectCall before) (env : DenEnv before) (fn : BFunction)
    (calleeEnv : DenEnv fn.parameters.reverse)
    (found : findFunction functions call.name = some fn)
    (bound : bindArgsFor env.toEnv call.args fn.parameters =
      (some calleeEnv.toEnv : Option (Umgebung fn.parameters.reverse)))
    (kind : Abschluss)
    (evalBody : Den functions (DenSubject.braced fn.body calleeEnv) (.error kind))
    (evalBody_ih : ∀ rest : BCont fn.parameters.reverse,
      ∃ c, BaseSteps (startOfSubject (DenSubject.braced fn.body calleeEnv) rest functions) c ∧
        DenTarget functions rest (.error kind : Outcome fn.result fn.parameters.reverse) c) :
    ∀ rest : BCont (written.binding name false false :: before),
      ∃ c, BaseSteps (startOfSubject (DenSubject.core (result := result)
        (.bindCall name ordinary written valid call) env) rest functions) c ∧
        DenTarget functions rest (.error kind : Outcome result (written.binding name false false :: before)) c := by
  intro rest
  let binding : Binding := written.binding name false false
  let calleeRest : BCont (written.binding name false false :: before) :=
    restCont (BBlock.done : BBlock result (binding :: before) (binding :: before)) rest
  let rest' : BCont fn.parameters.reverse :=
    BCont.cons (.callReturnBind env.toEnv binding
      (BBlock.done : BBlock result (binding :: before) (binding :: before)) rest) calleeRest
  have hstart := bindCall_start_eq_braced (functions := functions) (result := result)
    name ordinary written valid call env fn calleeEnv found bound rest
  change startOfSubject (DenSubject.core (result := result)
    (.bindCall name ordinary written valid call) env) rest functions =
    startOfSubject (DenSubject.braced fn.body calleeEnv) rest' functions at hstart
  rcases evalBody_ih rest' with ⟨c, run, target⟩
  refine ⟨c, ?_, ?_⟩
  · rw [hstart]
    exact run
  · simpa only [DenTarget] using target

/-- A binding call whose callee returns no value halts at the invalid-value reason: the bind-return
    frame finds an empty return slot. -/
theorem denSound_bindOk_returnedNone {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} (name : Identifier)
    (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name) (written : WrittenType)
    (valid : written.valid before) (call : DirectCall before) (env : DenEnv before) (fn : BFunction)
    (calleeEnv : DenEnv fn.parameters.reverse)
    (found : findFunction functions call.name = some fn)
    (bound : bindArgsFor env.toEnv call.args fn.parameters =
      (some calleeEnv.toEnv : Option (Umgebung fn.parameters.reverse)))
    (evalBody : Den functions (DenSubject.braced fn.body calleeEnv) (.returned none))
    (evalBody_ih : ∀ rest : BCont fn.parameters.reverse,
      ∃ c, BaseSteps (startOfSubject (DenSubject.braced fn.body calleeEnv) rest functions) c ∧
        DenTarget functions rest (.returned none : Outcome fn.result fn.parameters.reverse) c) :
    ∀ rest : BCont (written.binding name false false :: before),
      ∃ c, BaseSteps (startOfSubject (DenSubject.core (result := result)
        (.bindCall name ordinary written valid call) env) rest functions) c ∧
        DenTarget functions rest (.error .ungueltigerWert : Outcome result (written.binding name false false :: before)) c := by
  intro rest
  let binding : Binding := written.binding name false false
  let calleeRest : BCont (written.binding name false false :: before) :=
    restCont (BBlock.done : BBlock result (binding :: before) (binding :: before)) rest
  let rest' : BCont fn.parameters.reverse :=
    BCont.cons (.callReturnBind env.toEnv binding
      (BBlock.done : BBlock result (binding :: before) (binding :: before)) rest) calleeRest
  have hstart := bindCall_start_eq_braced (functions := functions) (result := result)
    name ordinary written valid call env fn calleeEnv found bound rest
  change startOfSubject (DenSubject.core (result := result)
    (.bindCall name ordinary written valid call) env) rest functions =
    startOfSubject (DenSubject.braced fn.body calleeEnv) rest' functions at hstart
  rcases evalBody_ih rest' with ⟨c, run, target⟩
  rcases (by simpa only [DenTarget] using target :
      ∃ env' : Umgebung fn.parameters.reverse,
        c = (seekReturn none env' functions rest').getD
          (mk env' BCont.nil (.done none) functions)) with ⟨env', hc⟩
  let final : BaseConfig := mk env.toEnv BCont.nil (.held .ungueltigerWert) functions
  have hc' : c = final := by
    rw [hc]
    unfold final
    simp only [rest', seekReturn, Option.getD, halt, calleeRest]
  refine ⟨final, ?_, ?_⟩
  · rw [hstart]
    refine run.trans ?_
    rw [hc']
    exact .refl
  · unfold final
    constructor
    · rfl
    · unfold baseStep
      rfl


/-- A binding call whose callee returns a value of the wrong type halts at the invalid-value reason. -/
theorem denSound_bindOk_returnedWrong {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} (name : Identifier)
    (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name) (written : WrittenType)
    (valid : written.valid before) (call : DirectCall before) (env : DenEnv before) (fn : BFunction)
    (calleeEnv : DenEnv fn.parameters.reverse)
    (found : findFunction functions call.name = some fn)
    (bound : bindArgsFor env.toEnv call.args fn.parameters =
      (some calleeEnv.toEnv : Option (Umgebung fn.parameters.reverse)))
    (value : DenValue) (neq : value.1 ≠ (written.binding name false false).type)
    (evalBody : Den functions (DenSubject.braced fn.body calleeEnv) (.returned (some value)))
    (evalBody_ih : ∀ rest : BCont fn.parameters.reverse,
      ∃ c, BaseSteps (startOfSubject (DenSubject.braced fn.body calleeEnv) rest functions) c ∧
        DenTarget functions rest (.returned (some value) : Outcome fn.result fn.parameters.reverse) c) :
    ∀ rest : BCont (written.binding name false false :: before),
      ∃ c, BaseSteps (startOfSubject (DenSubject.core (result := result)
        (.bindCall name ordinary written valid call) env) rest functions) c ∧
        DenTarget functions rest (.error .ungueltigerWert : Outcome result (written.binding name false false :: before)) c := by
  intro rest
  let binding : Binding := written.binding name false false
  let calleeRest : BCont (written.binding name false false :: before) :=
    restCont (BBlock.done : BBlock result (binding :: before) (binding :: before)) rest
  let rest' : BCont fn.parameters.reverse :=
    BCont.cons (.callReturnBind env.toEnv binding
      (BBlock.done : BBlock result (binding :: before) (binding :: before)) rest) calleeRest
  have hstart := bindCall_start_eq_braced (functions := functions) (result := result)
    name ordinary written valid call env fn calleeEnv found bound rest
  change startOfSubject (DenSubject.core (result := result)
    (.bindCall name ordinary written valid call) env) rest functions =
    startOfSubject (DenSubject.braced fn.body calleeEnv) rest' functions at hstart
  rcases evalBody_ih rest' with ⟨c, run, target⟩
  rcases (by simpa only [DenTarget] using target :
      ∃ env' : Umgebung fn.parameters.reverse,
        c = (seekReturn (some ⟨value.1, value.2⟩) env' functions rest').getD
          (mk env' BCont.nil (.done (some ⟨value.1, value.2⟩)) functions)) with ⟨env', hc⟩
  let final : BaseConfig := mk env.toEnv BCont.nil (.held .ungueltigerWert) functions
  have hc' : c = final := by
    rw [hc]
    unfold final
    simp only [rest', seekReturn, Option.getD, binding, neq, if_neg, if_false, halt]
  refine ⟨final, ?_, ?_⟩
  · rw [hstart]
    refine run.trans ?_
    rw [hc']
    exact .refl
  · unfold final
    constructor
    · rfl
    · unfold baseStep
      rfl

/-- A binding call whose callee breaks to a mark in the caller resumes at that mark. -/
theorem denSound_bindOk_broke {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} (name : Identifier)
    (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name) (written : WrittenType)
    (valid : written.valid before) (call : DirectCall before) (env : DenEnv before) (fn : BFunction)
    (calleeEnv : DenEnv fn.parameters.reverse)
    (found : findFunction functions call.name = some fn)
    (bound : bindArgsFor env.toEnv call.args fn.parameters =
      (some calleeEnv.toEnv : Option (Umgebung fn.parameters.reverse)))
    (label : Identifier) (pack : EnvPack)
    (evalBody : Den functions (DenSubject.braced fn.body calleeEnv) (.broke label pack))
    (evalBody_ih : ∀ rest : BCont fn.parameters.reverse,
      ∃ c, BaseSteps (startOfSubject (DenSubject.braced fn.body calleeEnv) rest functions) c ∧
        DenTarget functions rest (.broke label pack : Outcome fn.result fn.parameters.reverse) c) :
    ∀ rest : BCont (written.binding name false false :: before),
      (∃ next : BaseConfig, seekBreak label functions rest = some next) →
      ∃ c, BaseSteps (startOfSubject (DenSubject.core (result := result)
        (.bindCall name ordinary written valid call) env) rest functions) c ∧
        DenTarget functions rest (.broke label pack : Outcome result (written.binding name false false :: before)) c := by
  intro rest caught
  let binding : Binding := written.binding name false false
  let calleeRest : BCont (written.binding name false false :: before) :=
    restCont (BBlock.done : BBlock result (binding :: before) (binding :: before)) rest
  let rest' : BCont fn.parameters.reverse :=
    BCont.cons (.callReturnBind env.toEnv binding
      (BBlock.done : BBlock result (binding :: before) (binding :: before)) rest) calleeRest
  have hstart := bindCall_start_eq_braced (functions := functions) (result := result)
    name ordinary written valid call env fn calleeEnv found bound rest
  change startOfSubject (DenSubject.core (result := result)
    (.bindCall name ordinary written valid call) env) rest functions =
    startOfSubject (DenSubject.braced fn.body calleeEnv) rest' functions at hstart
  rcases evalBody_ih rest' with ⟨c, run, target⟩
  have hseek : seekBreak label functions rest' = seekBreak label functions rest := by
    simp only [rest', calleeRest, restCont, seekBreak]
  refine ⟨c, ?_, ?_⟩
  · rw [hstart]
    exact run
  · rcases (by simpa only [DenTarget] using target :
        ∃ calleeScopeEnv : Umgebung fn.parameters.reverse,
          c = (seekBreak label functions rest').getD
            (halt calleeScopeEnv rest' functions (Abschluss.ueberlauf (some label)))) with
      ⟨calleeScopeEnv, hc⟩
    rw [hc, hseek]
    rcases caught with ⟨next, hnext⟩
    rcases seekBreak_found_env label hnext with ⟨loopEnv, outer, hnextEq⟩
    refine ⟨loopEnv, ?_⟩
    rw [hnext]
    simp only [Option.getD]
    rw [hnextEq]

end Gabbro.Core.Base.Den

end
