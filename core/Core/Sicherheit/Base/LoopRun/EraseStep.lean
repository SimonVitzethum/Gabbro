module

public import Core.Sicherheit.Base.LoopRun.Erase

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! Every deterministic step commutes with erasure of the bottom continuation. Search operations
    are covered by the erasure lemmas for `seekBreak` and `seekReturn`, call frames by recursive
    erasure of their stored caller continuation. -/

theorem runVariantArms_erase {result : Option (Ty .value)} {scope : Scope} (index : Nat)
    (payload : Option Dynamisch) (env : Umgebung scope) (functions : List BFunction)
    (below : BCont scope) (status : BStatus)
    {labels : List Identifier} {payloads : List (Option (Ty .value))} {allow : Bool}
    (arms : Gabbro.Core.Base.BVariantArms result scope allow labels payloads) :
    Option.map eraseConfig (runVariantArms index payload env functions below status arms) =
      runVariantArms index payload env functions (eraseCont below) status arms := by
  match arms with
  | .done => rfl
  | .nullary _ _ body rest =>
      cases body with
      | braces block =>
          by_cases hi : index = 0
          · simp only [runVariantArms, hi, ↓reduceIte]
            exact enterBraced_erase block below env status functions
          · simp only [runVariantArms, hi, ↓reduceIte]
            exact runVariantArms_erase (index - 1) payload env functions below status rest
  | .payload (type := armType) _ binder _ body rest =>
      cases body with
      | braces block =>
          by_cases hi : index = 0
          · simp only [runVariantArms, hi, ↓reduceIte]
            cases payload with
            | none => rfl
            | some value =>
                rcases value with ⟨ty, widened⟩
                by_cases hty : ty = armType
                · simp only [hty, ↓reduceDIte]
                  exact enterBraced_erase block (BCont.cons (BFrame.braced [payloadBinding binder armType] (by rfl)) below)
                    (Umgebung.erweitere env (payloadBinding binder armType) (cast (congrArg Wert hty) widened))
                    status functions
                · simp only [hty, ↓reduceDIte]
                  rfl
          · simp only [runVariantArms, hi, ↓reduceIte]
            exact runVariantArms_erase (index - 1) payload env functions below status rest
  | .wildcard body _ _ =>
      cases body with
      | braces block =>
          simp only [runVariantArms]
          exact enterBraced_erase block below env status functions

theorem enterDirect_erase {result : Option (Ty .value)} {scope : Scope} (fn : BFunction)
    (args : List (TypedExpr scope)) (callerEnv : Umgebung scope)
    (returnFrame : BFrame scope fn.parameters.reverse) (calleeRest : BCont scope) (functions : List BFunction) :
    Option.map eraseConfig (enterDirect (result := result) fn args callerEnv returnFrame calleeRest functions) =
      enterDirect (result := result) fn args callerEnv (eraseFrame returnFrame) (eraseCont calleeRest) functions := by
  cases hbind : bindArgsFor callerEnv args fn.parameters with
  | none =>
      simp only [enterDirect, hbind, Option.map_some]
      exact halt_erase callerEnv calleeRest functions .ungueltigerWert
  | some calleeEnv =>
      cases hbody : fn.body with
      | braces block =>
          simp only [enterDirect, hbind, hbody, Option.map_some]
          exact enterBraced_erase block (BCont.cons returnFrame calleeRest) calleeEnv .running functions

theorem enterForIteration_erase {result : Option (Ty .value)} {scope : Scope} (binding : Binding)
    (rlo rhi start stop current : Int) (typeEq : binding.type = .int rlo rhi)
    (startLower : rlo ≤ start) (stopUpper : stop ≤ rhi) (fromStart : start ≤ current)
    (inside : current ≤ stop) (body : BBraced result (binding :: scope))
    (env : Umgebung scope) (outerRest : BCont scope) (functions : List BFunction) :
    Option.map eraseConfig (enterForIteration binding rlo rhi start stop current typeEq startLower
      stopUpper fromStart inside body env outerRest functions) =
      enterForIteration binding rlo rhi start stop current typeEq startLower stopUpper fromStart
        inside body env (eraseCont outerRest) functions := by
  cases body with
  | braces block =>
      unfold enterForIteration
      simp only
      exact enterBraced_erase block
        (BCont.cons (BFrame.braced [binding] (by rfl))
          (BCont.cons (BFrame.forLoop binding rlo rhi start stop (current + 1) typeEq
            startLower stopUpper (by omega) (.braces block)) outerRest))
        (Umgebung.erweitere env binding _) .running functions

theorem stepCore_erase {result : Option (Ty .value)} {before middle after : Scope}
    (env : Umgebung before) (functions : List BFunction) (form : BCore result before middle)
    (rest : BBlock result middle after) (outerRest : BCont after) :
    Option.map eraseConfig (stepCore env functions form rest outerRest) =
      stepCore env functions form rest (eraseCont outerRest) := by
  cases form with
  | letImmutable name ordinary value =>
      simp only [stepCore]
      exact advance_erase _ _ _ _ _
  | letMutable name ordinary written valid value fits =>
      simp only [stepCore]
      exact advance_erase _ _ _ _ _
  | letMutableValue name ordinary value =>
      simp only [stepCore]
      exact advance_erase _ _ _ _ _
  | assign ref visible writable value fits =>
      by_cases hdiv : exprDividesByZero env value
      · simp only [stepCore, hdiv, ↓reduceIte, Option.map_some]
        exact halt_erase _ _ _ _
      · simp only [stepCore, hdiv, ↓reduceIte]
        exact advance_erase _ _ _ _ _
  | assignField ref visible writable field index written value fits =>
      by_cases hdiv : exprDividesByZero env value
      · simp only [stepCore, hdiv, ↓reduceIte, Option.map_some]
        exact halt_erase _ _ _ _
      · simp only [stepCore, hdiv, ↓reduceIte]
        exact advance_erase _ _ _ _ _
  | ite condition yes no =>
      by_cases hcond : exprBool env condition
      · cases yes with
        | braces block =>
            simp only [stepCore, hcond, ↓reduceIte]
            exact enterBraced_erase block (restCont rest outerRest) env .running functions
      · cases no with
        | braces block =>
            simp only [stepCore, hcond, ↓reduceIte]
            exact enterBraced_erase block (restCont rest outerRest) env .running functions
  | variantMatch value arms =>
      cases hdiv : exprDividesByZero env value with
      | true =>
          simp only [stepCore]
          rw [hdiv]
          simp only [eq_self_iff_true, if_true, Option.map_some]
          exact halt_erase _ _ _ _
      | false =>
          simp only [stepCore]
          rw [hdiv]
          simp only [Bool.false_eq_true, if_false]
          cases hrun : runVariantArms (variantCase (variantCasesOf value)
            (by simpa only [variantCasesOf, variantValueType, Wert] using (value.wert env))).1
            (variantCase (variantCasesOf value)
            (by simpa only [variantCasesOf, variantValueType, Wert] using (value.wert env))).2
            env functions (restCont rest outerRest) .running arms with
          | none =>
              have hrunE := runVariantArms_erase
                (variantCase (variantCasesOf value)
                  (by simpa only [variantCasesOf, variantValueType, Wert] using (value.wert env))).1
                (variantCase (variantCasesOf value)
                  (by simpa only [variantCasesOf, variantValueType, Wert] using (value.wert env))).2
                env functions (restCont rest outerRest) .running arms
              rw [eraseCont_restCont] at hrunE
              simp only [hrun, Option.map_none] at hrunE
              simp only [hrun]
              rw [← hrunE]
              simp only [Option.map_some]
              exact halt_erase _ _ _ _
          | some nxt =>
              have hrunE := runVariantArms_erase
                (variantCase (variantCasesOf value)
                  (by simpa only [variantCasesOf, variantValueType, Wert] using (value.wert env))).1
                (variantCase (variantCasesOf value)
                  (by simpa only [variantCasesOf, variantValueType, Wert] using (value.wert env))).2
                env functions (restCont rest outerRest) .running arms
              rw [eraseCont_restCont] at hrunE
              simp only [hrun, Option.map_some] at hrunE
              simp only [hrun]
              rw [← hrunE]
              rfl
  | optionMatch value binder ordinary someBranch noneBranch =>
      cases hopt : optionPayload (value.wert env) with
      | some payload =>
          cases someBranch with
          | braces block =>
              simp only [stepCore, hopt]
              exact enterBraced_erase block
                (BCont.cons (BFrame.braced [optionBinder binder payload] (by rfl)) (restCont rest outerRest))
                (Umgebung.erweitere env (optionBinder binder payload) payload) .running functions
      | none =>
          cases noneBranch with
          | braces block =>
              simp only [stepCore, hopt]
              exact enterBraced_erase block (restCont rest outerRest) env .running functions
  | whileMeasure condition measure body =>
      by_cases hcond : !(exprBool env condition)
      · simp only [stepCore, hcond, ↓reduceIte]
        exact advance_erase _ _ _ _ _
      · cases body with
        | braces block =>
            simp only [stepCore, hcond, ↓reduceIte]
            exact enterBraced_erase block
              (BCont.cons (BFrame.loop condition measure (.braces block) (measureValue env measure))
                (restCont rest outerRest)) env .running functions
  | forRange name ordinary lo hi staticLo staticHi body =>
      by_cases hinside : (lo.wert env).wert ≤ (hi.wert env).wert
      · simp only [stepCore, hinside, ↓reduceDIte]
        exact enterForIteration_erase _ _ _ _ _ _ _ _ _ _ _ body env (restCont rest outerRest) functions
      · simp only [stepCore, hinside, ↓reduceDIte]
        exact advance_erase _ _ _ _ _
  | forever label body =>
      cases body with
      | braces block =>
          cases label with
          | none =>
              simp only [stepCore]
              exact enterBraced_erase block
                (BCont.cons (BFrame.foreverLoop (.braces block)) (restCont rest outerRest))
                env .running functions
          | some l =>
              simp only [stepCore]
              exact enterBraced_erase block
                (BCont.cons (BFrame.foreverLoop (.braces block))
                  (BCont.cons (BFrame.breakMark l env) (restCont rest outerRest)))
                env .running functions
  | callDirect callee =>
      cases hfind : findFunction functions callee.name with
      | none =>
          simp only [stepCore, hfind, Option.map_some]
          exact halt_erase _ _ _ _
      | some fn =>
          simp only [stepCore, hfind]
          exact enterDirect_erase fn callee.args env
            (BFrame.callReturnVoid env (restCont rest outerRest)) (restCont rest outerRest) functions
  | callIndirect target args =>
      cases hfn : functions[(target.wert env).wert.toNat]? with
      | none =>
          simp only [stepCore, hfn, Option.map_some]
          exact halt_erase _ _ _ _
      | some fn =>
          simp only [stepCore, hfn]
          exact enterDirect_erase fn args env
            (BFrame.callReturnVoid env (restCont rest outerRest)) (restCont rest outerRest) functions
  | returnValue declared value fits =>
      simp only [stepCore]
      exact seekReturn_erase _ _ _ _
  | returnVoid declared =>
      simp only [stepCore]
      exact seekReturn_erase _ _ _ _
  | «break» label =>
      cases hseek : seekBreak label functions (restCont rest outerRest) with
      | none =>
          have hseekE : seekBreak label functions (restCont rest (eraseCont outerRest)) = none := by
            rw [← eraseCont_restCont]
            rw [← seekBreak_erase label functions (restCont rest outerRest)]
            simp only [hseek, Option.map_none]
          simp only [stepCore, hseek, hseekE, Option.map_some]
          exact halt_erase _ _ _ _
      | some next =>
          have hseekE := seekBreak_erase label functions (restCont rest outerRest)
          rw [eraseCont_restCont] at hseekE
          simp only [stepCore, hseek, Option.map_some] at hseekE
          simp only [stepCore, hseek, Option.map_some]
          rw [hseekE]
          cases hB : seekBreak label functions (restCont rest (eraseCont outerRest)) with
          | none =>
              rw [hB] at hseekE
              cases hseekE
          | some n => rfl
  | letTuple pattern annotation checked value =>
      cases hslots : prependSlots env (tupleNamedSlots pattern (tupleTypes value) (value.wert env))
          (pattern.bindings (tupleTypes value)) with
      | none =>
          simp only [stepCore, hslots, Option.map_some]
          rfl
      | some extended =>
          simp only [stepCore, hslots]
          exact advance_erase _ _ _ _ _
  | letOption mutable name ordinary carrier resolved value =>
      simp only [stepCore]
      exact advance_erase _ _ _ _ _
  | bindCall name ordinary written valid call =>
      cases hfind : findFunction functions call.name with
      | none =>
          simp only [stepCore, hfind, Option.map_some]
          rfl
      | some fn =>
          cases hbind : bindArgsFor env call.args fn.parameters with
          | none =>
              simp only [stepCore, hfind, hbind, Option.map_some]
              rfl
          | some calleeEnv =>
              cases hbody : fn.body with
              | braces block =>
                  simp only [stepCore, hfind, hbind, hbody, enterBraced, Option.map_some]
                  exact enterBraced_erase block
                    (BCont.cons
                      (BFrame.callReturnBind env (written.binding name false false) rest outerRest)
                      (restCont rest outerRest)) calleeEnv .running functions
  | returnOption declared initializer =>
      simp only [stepCore]
      exact seekReturn_erase _ _ _ _
  | narrowElse source visible publicSource lower upper ordered failure =>
      by_cases hinside : lower ≤ (env source).wert ∧ (env source).wert ≤ upper
      · simp only [stepCore, hinside, ↓reduceDIte]
        exact advance_erase _ _ _ _ _
      · cases failure with
        | void label =>
            simp only [stepCore, hinside, ↓reduceDIte]
            exact seekReturn_erase _ _ _ _
        | value label value fits =>
            simp only [stepCore, hinside, ↓reduceDIte]
            exact seekReturn_erase _ _ _ _

theorem stepStmt_erase {result : Option (Ty .value)} {before middle after : Scope}
    (env : Umgebung before) (functions : List BFunction) (stmt : BStmt result before middle)
    (rest : BBlock result middle after) (outerRest : BCont after) :
    Option.map eraseConfig (stepStmt env functions stmt rest outerRest) =
      stepStmt env functions stmt rest (eraseCont outerRest) := by
  cases stmt with
  | empty =>
      simp only [stepStmt]
      exact advance_erase _ _ _ _ _
  | seq first second =>
      simp only [stepStmt]
      exact advance_erase _ _ _ _ _
  | core form =>
      simp only [stepStmt]
      exact stepCore_erase env functions form rest outerRest
  | memory form | concurrency form | external form | security form =>
      simp only [stepStmt, Option.map_some]
      rfl

theorem stepBlock_erase {result : Option (Ty .value)} {before after : Scope}
    (env : Umgebung before) (functions : List BFunction) (current : BBlock result before after)
    (outerRest : BCont after) :
    Option.map eraseConfig (stepBlock env functions current outerRest) =
      stepBlock env functions current (eraseCont outerRest) := by
  cases current with
  | done =>
      simp only [stepBlock, Option.map_some]
      rfl
  | step stmt rest =>
      simp only [stepBlock]
      exact stepStmt_erase env functions stmt rest outerRest

theorem stepFrame_erase {outer inner : Scope} (env : Umgebung inner) (functions : List BFunction)
    (frame : BFrame outer inner) (outerRest : BCont outer) :
    Option.map eraseConfig (stepFrame env functions frame outerRest) =
      stepFrame env functions (eraseFrame frame) (eraseCont outerRest) := by
  cases frame with
  | block current =>
      simp only [eraseFrame]
      exact stepBlock_erase env functions current outerRest
  | braced bindings identity =>
      simp only [eraseFrame, stepFrame, Option.map_some]
      rfl
  | loop condition measure body remaining =>
      cases body with
      | braces block =>
          by_cases hcond : !(exprBool env condition)
          · simp only [eraseFrame, stepFrame, hcond, ↓reduceDIte, ↓reduceIte, Option.map_some]
            rfl
          · by_cases hge : measureValue env measure >= remaining
            · simp only [eraseFrame, stepFrame, hcond, ↓reduceDIte, ↓reduceIte, hge,
                Option.map_some]
              exact halt_erase _ _ _ _
            · simp only [eraseFrame, stepFrame, hcond, ↓reduceDIte, ↓reduceIte, hge]
              exact enterBraced_erase block
                (BCont.cons (BFrame.loop condition measure (.braces block) (measureValue env measure))
                  outerRest) env .running functions
  | forLoop binding rlo rhi start stop current typeEq startLower stopUpper fromStart body =>
      by_cases hdone : stop < current
      · simp only [eraseFrame, stepFrame, hdone, ↓reduceDIte, Option.map_some]
        rfl
      · cases body with
        | braces block =>
            simp only [eraseFrame, stepFrame, hdone, ↓reduceDIte]
            exact enterForIteration_erase binding rlo rhi start stop current typeEq startLower
              stopUpper fromStart (by omega) (.braces block) env outerRest functions
  | foreverLoop body =>
      cases body with
      | braces block =>
          simp only [eraseFrame, stepFrame]
          exact enterBraced_erase block (BCont.cons (BFrame.foreverLoop (.braces block)) outerRest)
            env .running functions
  | breakMark label loopEnv =>
      simp only [eraseFrame, stepFrame, Option.map_none]
  | callReturnVoid callerEnv callerRest =>
      simp only [eraseFrame, stepFrame, Option.map_some]
      rfl
  | callReturnBind callerEnv binding rest outerRest' =>
      simp only [eraseFrame, stepFrame, Option.map_some, halt, mk, eraseConfig, eraseCont]

theorem stepFrameTotal_erase {outer inner : Scope} (env : Umgebung inner) (functions : List BFunction)
    (frame : BFrame outer inner) (outerRest : BCont outer) :
    eraseConfig (stepFrameTotal env functions frame outerRest) =
      stepFrameTotal env functions (eraseFrame frame) (eraseCont outerRest) := by
  unfold stepFrameTotal
  cases hstep : stepFrame env functions frame outerRest with
  | none =>
      have hnone : stepFrame env functions (eraseFrame frame) (eraseCont outerRest) = none := by
        rw [← stepFrame_erase env functions frame outerRest]
        simp only [hstep, Option.map_none]
      simp only [hstep, hnone, Option.getD_none, eraseConfig, eraseCont, mk]
  | some next =>
      have hsome : stepFrame env functions (eraseFrame frame) (eraseCont outerRest) = some (eraseConfig next) := by
        rw [← stepFrame_erase env functions frame outerRest]
        simp only [hstep, Option.map_some]
      simp only [hstep, hsome, Option.getD_some]

theorem baseStep_erase {c next : BaseConfig} (step : BaseStep c next) :
    BaseStep (eraseConfig c) (eraseConfig next) := by
  unfold BaseStep at step ⊢
  rcases c with ⟨env, rest, status, functions⟩
  cases status with
  | running =>
      cases rest with
      | nil =>
          unfold baseStep at step ⊢
          simp only [mk, eraseConfig, eraseCont] at step ⊢
          cases step
      | cons frame outer =>
          unfold baseStep at step ⊢
          simp only [mk, eraseConfig, eraseCont] at step ⊢
          cases step
          exact congrArg some ((stepFrameTotal_erase env functions frame outer).symm)
  | done slot =>
      unfold baseStep at step ⊢
      simp only [mk, eraseConfig] at step ⊢
      cases step
  | held reason =>
      unfold baseStep at step ⊢
      simp only [mk, eraseConfig] at step ⊢
      cases step

end Gabbro.Core.Base.Impl

end
