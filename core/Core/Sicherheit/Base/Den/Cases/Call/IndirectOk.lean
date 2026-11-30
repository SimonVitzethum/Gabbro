module

public import Core.Sicherheit.Base.Den.SoundProof
public import Core.Sicherheit.Base.Den.Cases.Call.CallOk

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- Entering a well-formed indirect call places the callee body below the call-return frame, exactly
    where the braced-body subject starts under that continuation. -/
theorem callIndirect_start_eq_braced {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {lo hi : Int} (target : Expr before (.int lo hi))
    (args : List (TypedExpr before)) (env : DenEnv before) (fn : BFunction)
    (calleeEnv : DenEnv fn.parameters.reverse)
    (present : functions[(target.wert env.toEnv).wert.toNat]? = some fn)
    (bound : bindArgsFor env.toEnv args fn.parameters =
      (some calleeEnv.toEnv : Option (Umgebung fn.parameters.reverse))) :
    ∀ rest : BCont before,
      startOfSubject (DenSubject.core (result := result) (.callIndirect target args) env) rest functions =
      startOfSubject (DenSubject.braced fn.body calleeEnv)
        (BCont.cons (.callReturnVoid env.toEnv
          (restCont (BBlock.done : BBlock result before before) rest))
          (restCont (BBlock.done : BBlock result before before) rest)) functions := by
  intro rest
  cases hbody : fn.body with
  | braces block =>
      unfold startOfSubject
      simp only [stepCore, present, Option.getD, enterDirect, bound, enterBraced, mk, hbody]
      congr

/-- An indirect call whose callee returns resumes the caller after one counted step. -/
theorem denSound_indirectOk_returned {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {lo hi : Int} (target : Expr before (.int lo hi))
    (args : List (TypedExpr before)) (env : DenEnv before) (fn : BFunction)
    (calleeEnv : DenEnv fn.parameters.reverse)
    (present : functions[(target.wert env.toEnv).wert.toNat]? = some fn)
    (bound : bindArgsFor env.toEnv args fn.parameters =
      (some calleeEnv.toEnv : Option (Umgebung fn.parameters.reverse)))
    {value : Option DenValue}
    (evalBody : Den functions (DenSubject.braced fn.body calleeEnv) (.returned value))
    (evalBody_ih : ∀ rest : BCont fn.parameters.reverse,
      ∃ c, BaseSteps (startOfSubject (DenSubject.braced fn.body calleeEnv) rest functions) c ∧
        DenTarget functions rest (.returned value : Outcome fn.result fn.parameters.reverse) c) :
    ∀ rest : BCont before,
      ∃ c, BaseSteps (startOfSubject
          (DenSubject.core (result := result) (.callIndirect target args) env) rest functions) c ∧
        DenTarget functions rest (.normal (DenEnv.ofEnv env.toEnv) : Outcome result before) c := by
  intro rest
  let calleeRest : BCont before := restCont (BBlock.done : BBlock result before before) rest
  let rest' : BCont fn.parameters.reverse :=
    BCont.cons (.callReturnVoid env.toEnv calleeRest) calleeRest
  have hstart := callIndirect_start_eq_braced (functions := functions) (result := result)
    target args env fn calleeEnv present bound rest
  change startOfSubject (DenSubject.core (result := result) (.callIndirect target args) env) rest functions =
    startOfSubject (DenSubject.braced fn.body calleeEnv) rest' functions at hstart
  rcases evalBody_ih rest' with ⟨c, run, target⟩
  rcases (by simpa only [DenTarget] using target :
      ∃ env' : Umgebung fn.parameters.reverse,
        c = (seekReturn value env' functions rest').getD
          (mk env' BCont.nil (.done value) functions)) with ⟨env', hc⟩
  have hc' : c = mk env.toEnv calleeRest .running functions := by
    rw [hc]
    simp only [rest', seekReturn, Option.getD]
  let final : BaseConfig := mk env.toEnv rest .running functions
  refine ⟨final, ?_, ?_⟩
  · rw [hstart]
    refine run.trans ?_
    rw [hc']
    apply BaseStep.steps
    unfold BaseStep
    change baseStep (mk env.toEnv
      (restCont (BBlock.done : BBlock result before before) rest) .running functions) = some final
    unfold final
    unfold baseStep stepFrameTotal stepFrame stepBlock restCont
    rfl
  · unfold final
    simp only [DenTarget]
    congr

/-- An indirect call whose callee stops at an error leaves the caller below the same held reason. -/
theorem denSound_indirectOk_error {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {lo hi : Int} (target : Expr before (.int lo hi))
    (args : List (TypedExpr before)) (env : DenEnv before) (fn : BFunction)
    (calleeEnv : DenEnv fn.parameters.reverse)
    (present : functions[(target.wert env.toEnv).wert.toNat]? = some fn)
    (bound : bindArgsFor env.toEnv args fn.parameters =
      (some calleeEnv.toEnv : Option (Umgebung fn.parameters.reverse)))
    (kind : Abschluss)
    (evalBody : Den functions (DenSubject.braced fn.body calleeEnv) (.error kind))
    (evalBody_ih : ∀ rest : BCont fn.parameters.reverse,
      ∃ c, BaseSteps (startOfSubject (DenSubject.braced fn.body calleeEnv) rest functions) c ∧
        DenTarget functions rest (.error kind : Outcome fn.result fn.parameters.reverse) c) :
    ∀ rest : BCont before,
      ∃ c, BaseSteps (startOfSubject
          (DenSubject.core (result := result) (.callIndirect target args) env) rest functions) c ∧
        DenTarget functions rest (.error kind : Outcome result before) c := by
  intro rest
  let calleeRest : BCont before := restCont (BBlock.done : BBlock result before before) rest
  let rest' : BCont fn.parameters.reverse :=
    BCont.cons (.callReturnVoid env.toEnv calleeRest) calleeRest
  have hstart := callIndirect_start_eq_braced (functions := functions) (result := result)
    target args env fn calleeEnv present bound rest
  change startOfSubject (DenSubject.core (result := result) (.callIndirect target args) env) rest functions =
    startOfSubject (DenSubject.braced fn.body calleeEnv) rest' functions at hstart
  rcases evalBody_ih rest' with ⟨c, run, target⟩
  refine ⟨c, ?_, ?_⟩
  · rw [hstart]
    exact run
  · simpa only [DenTarget] using target

/-- An indirect call whose callee breaks to a mark in the caller resumes at that mark. -/
theorem denSound_indirectOk_broke {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {lo hi : Int} (target : Expr before (.int lo hi))
    (args : List (TypedExpr before)) (env : DenEnv before) (fn : BFunction)
    (calleeEnv : DenEnv fn.parameters.reverse)
    (present : functions[(target.wert env.toEnv).wert.toNat]? = some fn)
    (bound : bindArgsFor env.toEnv args fn.parameters =
      (some calleeEnv.toEnv : Option (Umgebung fn.parameters.reverse)))
    (label : Identifier) (pack : EnvPack)
    (evalBody : Den functions (DenSubject.braced fn.body calleeEnv) (.broke label pack))
    (evalBody_ih : ∀ rest : BCont fn.parameters.reverse,
      ∃ c, BaseSteps (startOfSubject (DenSubject.braced fn.body calleeEnv) rest functions) c ∧
        DenTarget functions rest (.broke label pack : Outcome fn.result fn.parameters.reverse) c) :
    ∀ rest : BCont before, (∃ next : BaseConfig, seekBreak label functions rest = some next) →
      ∃ c, BaseSteps (startOfSubject
          (DenSubject.core (result := result) (.callIndirect target args) env) rest functions) c ∧
        DenTarget functions rest (.broke label pack : Outcome result before) c := by
  intro rest caught
  let calleeRest : BCont before := restCont (BBlock.done : BBlock result before before) rest
  let rest' : BCont fn.parameters.reverse :=
    BCont.cons (.callReturnVoid env.toEnv calleeRest) calleeRest
  have hstart := callIndirect_start_eq_braced (functions := functions) (result := result)
    target args env fn calleeEnv present bound rest
  change startOfSubject (DenSubject.core (result := result) (.callIndirect target args) env) rest functions =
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
    refine ⟨env.toEnv, ?_⟩
    rw [hnext]
    simp only [Option.getD]

end Gabbro.Core.Base.Den

end
