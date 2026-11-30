module

public import Core.Sicherheit.Base.Impl.ActiveLoops

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! The body-completion step is the only case in which `activeLoopsInv_step` needs its circular
    exposure premise. `activeLoopsInv_step_vc` replaces that premise by the written `LoopVC`
    induction step over the body run: the invariant at the head reached after the body is the first
    conjunct of `LoopVC` applied to a `BodyRel`. The remaining bridge is the extraction of that
    `BodyRel` from a concrete run, recorded as `BodyRelRunAussage` below and left open. -/

/-- The loop body used by the satisfiability witness: one assignment of zero to the mutable loop
    counter, then the empty block. The written condition holds exactly while the counter is
    positive, so a returned head has a strictly smaller written measure. -/
def vcWitnessCondition : Expr satScope .bool :=
  Expr.compare .gt satCounterExpr (Expr.lit 0)

def vcWitnessValue : Wert (.int 0 2) := ⟨0, by omega, by omega⟩

def vcWitnessStatement : BStmt satResult satScope satScope :=
  .core (.assign satCounterRef satCounterVisible (by rfl) (Expr.lit 0)
    (by simp only [Fits]; omega))

def vcWitnessBlock : BBlock satResult satScope satScope :=
  BBlock.step vcWitnessStatement BBlock.done

def vcWitnessBody : BBraced satResult satScope := BBraced.braces vcWitnessBlock

def vcWitnessLoop : LoopSite := .while vcWitnessCondition satMeasure vcWitnessBody

/-- The head configuration of one witness iteration and its successor configurations. The first
    step executes the assignment, the second finishes the block, the third pops the braced frame;
    the successor at the loop head then takes no step into the body because the condition is false. -/
def vcStart (env : Umgebung satScope) : BaseConfig :=
  mk env
    (BCont.cons (BFrame.block vcWitnessBlock)
      (BCont.cons (BFrame.braced (BBlock.bindings vcWitnessBlock) (BBlock.bindings_append vcWitnessBlock))
        (BCont.cons (BFrame.loop vcWitnessCondition satMeasure vcWitnessBody
          (measureValue env satMeasure)) BCont.nil)))
    .running []

def vcAfterAssign (env : Umgebung satScope) : BaseConfig :=
  mk (Umgebung.update satCounterRef vcWitnessValue env)
    (BCont.cons (BFrame.block (BBlock.done : BBlock satResult satScope satScope))
      (BCont.cons (BFrame.braced (BBlock.bindings vcWitnessBlock) (BBlock.bindings_append vcWitnessBlock))
        (BCont.cons (BFrame.loop vcWitnessCondition satMeasure vcWitnessBody
          (measureValue env satMeasure)) BCont.nil)))
    .running []

def vcAfterBlock (env : Umgebung satScope) : BaseConfig :=
  mk (Umgebung.update satCounterRef vcWitnessValue env)
    (BCont.cons (BFrame.braced (BBlock.bindings vcWitnessBlock) (BBlock.bindings_append vcWitnessBlock))
      (BCont.cons (BFrame.loop vcWitnessCondition satMeasure vcWitnessBody
        (measureValue env satMeasure)) BCont.nil))
    .running []

def vcAfterBraced (env : Umgebung satScope) : BaseConfig :=
  mk (Umgebung.update satCounterRef vcWitnessValue env)
    (BCont.cons (BFrame.loop vcWitnessCondition satMeasure vcWitnessBody
      (measureValue env satMeasure)) BCont.nil)
    .running []

def vcPopped (env : Umgebung satScope) : BaseConfig :=
  mk (Umgebung.update satCounterRef vcWitnessValue env) BCont.nil .running []

theorem vcStepAssign (env : Umgebung satScope) : BaseStep (vcStart env) (vcAfterAssign env) := by
  rfl

theorem vcStepBlock (env : Umgebung satScope) : BaseStep (vcAfterAssign env) (vcAfterBlock env) := by
  rfl

theorem vcStepBraced (env : Umgebung satScope) : BaseStep (vcAfterBlock env) (vcAfterBraced env) := by
  rfl

theorem vcUpdateHere (env : Umgebung satScope) :
    (Umgebung.update satCounterRef vcWitnessValue env) satCounterRef = vcWitnessValue := by
  unfold Umgebung.update
  dsimp

theorem vcConditionFalse (env : Umgebung satScope) :
    exprBool (Umgebung.update satCounterRef vcWitnessValue env) vcWitnessCondition = false := by
  simp only [exprBool, vcWitnessCondition, Expr.wert, Compare.eval, satCounterExpr, vcUpdateHere]
  simp only [vcWitnessValue, Zahl.literal]
  exact decide_eq_false (by omega)

theorem vcStepPopped (env : Umgebung satScope) :
    BaseStep (vcAfterBraced env) (vcPopped env) := by
  unfold BaseStep baseStep
  simp only [vcAfterBraced, vcPopped, mk, stepFrameTotal, stepFrame, vcConditionFalse,
    Bool.not_false, ↓reduceIte, Option.getD]

theorem vcStepsNilUnique {c target : BaseConfig} (run : BaseSteps c target)
    (empty : c.rest = BCont.nil) (running : c.status = .running) : target = c := by
  induction run with
  | refl => rfl
  | tail step rest ih =>
      unfold BaseStep baseStep at step
      simp only [running, empty] at step
      cases step

/-- A witness body run that still ends at a loop frame with the original remaining measure is the
    three-step prefix ending at `vcAfterBraced`: the fourth step pops the frame, and a configuration
    with an empty continuation takes no further step. -/
def vcStage (env : Umgebung satScope) (c : BaseConfig) : Prop :=
  c = vcStart env ∨ c = vcAfterAssign env ∨ c = vcAfterBlock env ∨
    c = vcAfterBraced env ∨ c = vcPopped env

theorem vcStage_step (env : Umgebung satScope) {c next : BaseConfig}
    (stage : vcStage env c) (step : BaseStep c next) : vcStage env next := by
  rcases stage with rfl | rfl | rfl | rfl | rfl
  · have eq := baseStep_det (vcStepAssign env) step
    subst next
    exact Or.inr (Or.inl rfl)
  · have eq := baseStep_det (vcStepBlock env) step
    subst next
    exact Or.inr (Or.inr (Or.inl rfl))
  · have eq := baseStep_det (vcStepBraced env) step
    subst next
    exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · have eq := baseStep_det (vcStepPopped env) step
    subst next
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · unfold BaseStep baseStep at step
    simp only [vcPopped, mk] at step
    cases step

theorem vcStage_steps (env : Umgebung satScope) {c target : BaseConfig}
    (run : BaseSteps c target) (stage : vcStage env c) : vcStage env target := by
  induction run with
  | refl => exact stage
  | tail step rest ih => exact ih (vcStage_step env stage step)

/-- The written condition of the witness holds exactly for a positive counter. -/
theorem vcConditionTrue {env : Umgebung satScope} (h : exprBool env vcWitnessCondition = true) :
    0 < (env satCounterRef).wert := by
  by_cases hlt : 0 < (env satCounterRef).wert
  · exact hlt
  · exfalso
    have hfalse : exprBool env vcWitnessCondition = false := by
      simp only [exprBool, vcWitnessCondition, Expr.wert, Compare.eval, satCounterExpr,
        Zahl.literal]
      exact decide_eq_false hlt
    rw [hfalse] at h
    cases h

def vcHeadIsLoop (c : BaseConfig) : Bool :=
  match c.rest with
  | .cons (.loop ..) _ => true
  | _ => false

/-- The witness loop satisfies its written verification condition: any body run returned to the
    head has set the counter to zero, which is strictly below the positive counter at the head. -/
theorem vcLoopVC : LoopVC [] satInvs ⟨vcWitnessLoop, []⟩ := by
  intro env _henclosing _hinv hcond env' hrel
  constructor
  · trivial
  · rcases hrel with ⟨final, run⟩
    have hpos := vcConditionTrue hcond
    have stage := vcStage_steps env run (Or.inl rfl)
    rcases stage with hstart | hassign | hblock | hbraced | hpopped
    · have h := congrArg vcHeadIsLoop hstart
      simp only [vcHeadIsLoop, vcStart] at h
      cases h
    · have h := congrArg vcHeadIsLoop hassign
      simp only [vcHeadIsLoop, vcAfterAssign] at h
      cases h
    · have h := congrArg vcHeadIsLoop hblock
      simp only [vcHeadIsLoop, vcAfterBlock] at h
      cases h
    · injection hbraced with _ henv
      have hval : env' satCounterRef = vcWitnessValue := by
        have happ := congrFun (congrFun henv (Ty.int 0 2)) satCounterRef
        simpa only [vcUpdateHere] using happ
      simp only [measureValue, satMeasure, satCounterExpr, Expr.wert]
      rw [hval]
      simp only [vcWitnessValue]
      omega
    · have h := congrArg vcHeadIsLoop hpopped
      simp only [vcHeadIsLoop, vcPopped] at h
      cases h

/-- The non-circular body-completion step: the invariant exposed at the head after a loop body is
    the first conjunct of the written `LoopVC` induction step over a body run. No premise states the
    invariant of the exposed frame. -/
def ActiveLoopsInvStepVCAussage : Prop :=
  ∀ (invs : (l : LoopSite) → LoopInv l) (functions : List BFunction)
    {scope : Scope} {result : Option (Ty .value)}
    (condition : Expr scope .bool) (measure : Measure scope) (body : BBraced result scope)
    (remaining : Nat) (outer : BCont scope) (status : BStatus)
    (enclosing : List (EnclosingLoop scope)) (env env' : Umgebung scope),
    EnclosingInv invs enclosing env →
    invs (.while condition measure body) env →
    exprBool env condition = true →
    BodyRel functions condition measure body env env' →
    LoopVC functions invs ⟨.while condition measure body, enclosing⟩ →
    ActiveLoopsInv invs
      (mk env' (BCont.cons (BFrame.loop condition measure body remaining) outer) status functions)

theorem activeLoopsInv_step_vc : ActiveLoopsInvStepVCAussage := by
  intro invs functions scope result condition measure body remaining outer status enclosing env env'
    henclosing hinv hcond hbody hvc
  change ∃ e : scope = scope, invs (.while condition measure body) (transportEnv e env')
  refine ⟨rfl, ?_⟩
  simpa only [transportEnv] using (hvc env henclosing hinv hcond env' hbody).1

/-- The premise bundle of `ActiveLoopsInvStepVCAussage` is jointly satisfiable. -/
def ActiveLoopsInvStepVCPremisesAussage : Prop :=
  ∃ (invs : (l : LoopSite) → LoopInv l) (functions : List BFunction)
    (scope : Scope) (result : Option (Ty .value))
    (condition : Expr scope .bool) (measure : Measure scope) (body : BBraced result scope)
    (remaining : Nat) (outer : BCont scope) (status : BStatus)
    (enclosing : List (EnclosingLoop scope)) (env env' : Umgebung scope),
      EnclosingInv invs enclosing env ∧ invs (.while condition measure body) env ∧
      exprBool env condition = true ∧ BodyRel functions condition measure body env env' ∧
      LoopVC functions invs ⟨.while condition measure body, enclosing⟩

def vcEnvOne : Umgebung satScope :=
  Umgebung.erweitere leereUmgebung satCounterBinding ⟨1, by omega, by omega⟩

theorem vcWitnessBodyRel :
    BodyRel [] vcWitnessCondition satMeasure vcWitnessBody vcEnvOne
      (Umgebung.update satCounterRef vcWitnessValue vcEnvOne) := by
  refine ⟨vcAfterBraced vcEnvOne, ?_⟩
  exact BaseSteps.tail (vcStepAssign vcEnvOne)
    (BaseSteps.tail (vcStepBlock vcEnvOne)
      (BaseSteps.tail (vcStepBraced vcEnvOne) BaseSteps.refl))

theorem vcEnvOneCondition : exprBool vcEnvOne vcWitnessCondition = true := by
  have hval : (vcEnvOne satCounterRef).wert = 1 := by
    rfl
  simp only [exprBool, vcWitnessCondition, Expr.wert, Compare.eval, satCounterExpr, Zahl.literal]
  simp only [hval]
  exact decide_eq_true (by omega)

theorem activeLoopsInvStepVC_erfuellbar : ActiveLoopsInvStepVCPremisesAussage := by
  refine ⟨satInvs, [], satScope, satResult, vcWitnessCondition, satMeasure, vcWitnessBody, 0,
    BCont.nil, .running, [], vcEnvOne, Umgebung.update satCounterRef vcWitnessValue vcEnvOne,
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold EnclosingInv
    intro e he
    cases he
  · trivial
  · exact vcEnvOneCondition
  · exact vcWitnessBodyRel
  · exact vcLoopVC

/-- The remaining bridge, stated but not proved here. It extracts a `BodyRel` from a concrete run
    of the braced body that returns to its loop frame. Closing it would discharge the premise of
    `activeLoopsInv_step_vc` inside an induction over `BaseSteps` and yield the run-level guarantee
    `activeLoopsInv_run` for reachable configurations under `BCoreChecked`. -/
def BodyRelRunAussage : Prop :=
  ∀ (functions : List BFunction) {scope : Scope} {result : Option (Ty .value)}
    (condition : Expr scope .bool) (measure : Measure scope) (body : BBraced result scope)
    (env0 env' : Umgebung scope) (remaining : Nat) (outer : BCont scope),
    match body with
    | .braces block =>
        BaseSteps
          (mk env0
            (BCont.cons (BFrame.block block)
              (BCont.cons (BFrame.braced (BBlock.bindings block) (BBlock.bindings_append block))
                (BCont.cons (BFrame.loop condition measure body remaining) outer)))
            .running functions)
          (mk env' (BCont.cons (BFrame.loop condition measure body remaining) outer) .running functions) →
        BodyRel functions condition measure body env0 env'

end Gabbro.Core.Base.Impl

end
