module

public import Core.Sicherheit.Base.LoopRun.BodyProjection

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! Step commutation for the continuation projection. Every frame operation above the loop frame
    pushes the same frames onto both continuations; the two search operations are handled by the
    lemmas that assume no matching frame below the loop frame. -/

/-- Advancing a block pushes the same block frame on both continuations. -/
theorem advance_proj {result : Option (Ty .value)} {before after : Scope} {scope : Scope} (outer : BCont scope)
    (env : Umgebung before) (block : BBlock result before after)
    {a b : BCont after} (h : ContProj outer a b) (status : BStatus)
    (functions : List BFunction) :
    ∃ na nb : BaseConfig, advance env block a status functions = some na ∧
      advance env block b status functions = some nb ∧ ConfigProj outer na nb := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  exact ConfigProj.proj _ _ _ (ContProj.push_same outer (BFrame.block block) h)

/-- Entering a braced body pushes the same block and braced frames on both continuations. -/
theorem enterBraced_proj {result : Option (Ty .value)} {before after : Scope} {scope : Scope} (outer : BCont scope)
    (block : BBlock result before after) {a b : BCont before} (h : ContProj outer a b)
    (env : Umgebung before) (status : BStatus) (functions : List BFunction) :
    ∃ na nb : BaseConfig, enterBraced block a env status functions = some na ∧
      enterBraced block b env status functions = some nb ∧ ConfigProj outer na nb := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  exact ConfigProj.proj _ _ _ (ContProj.push_same outer (BFrame.block block)
    (ContProj.push_same outer (BFrame.braced (BBlock.bindings block)
      (BBlock.bindings_append block)) h))

/-- Halting with the continuation rebuilt from the projected tail keeps both configurations equal. -/
theorem haltRest_proj {result : Option (Ty .value)} {before after : Scope} {scope : Scope} (outer : BCont scope)
    (env : Umgebung before) (rest : BBlock result before after)
    {a b : BCont after} (h : ContProj outer a b)
    (functions : List BFunction) (reason : Abschluss) :
    ∃ na nb : BaseConfig,
      halt env (restCont rest a) functions reason = na ∧
      halt env (restCont rest b) functions reason = nb ∧ ConfigProj outer na nb := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  exact ConfigProj.proj _ _ _ (ContProj.push_same outer (BFrame.block rest) h)

/-- A break search that stays above the loop frame yields a projected pair of steps. -/
theorem breakStep_proj {result : Option (Ty .value)} {before after : Scope} {scope : Scope} (outer : BCont scope)
    (env : Umgebung before) (functions : List BFunction) (label : Identifier)
    (rest : BBlock result before after) {a b : BCont after} (h : ContProj outer a b)
    (noBottom : seekBreak label functions outer = none)
    {nextA : BaseConfig} (stepA : seekBreak label functions (restCont rest a) = some nextA) :
    ∃ nextB : BaseConfig, seekBreak label functions (restCont rest b) = some nextB ∧
      ConfigProj outer nextA nextB := by
  apply seekBreak_proj outer (ContProj.push_same outer (BFrame.block rest) h) label functions noBottom
  exact stepA

/-- A return search that stays above the loop frame yields a projected pair of steps. -/
theorem returnStep_proj {result : Option (Ty .value)} {before after rScope : Scope} {scope : Scope} (outer : BCont scope)
    (env : Umgebung rScope) (functions : List BFunction) (slot : Option Slot)
    (rest : BBlock result before after) {a b : BCont after} (h : ContProj outer a b)
    (noBottom : seekReturn slot env functions outer = none)
    {nextA : BaseConfig} (stepA : seekReturn slot env functions (restCont rest a) = some nextA) :
    ∃ nextB : BaseConfig, seekReturn slot env functions (restCont rest b) = some nextB ∧
      ConfigProj outer nextA nextB := by
  apply seekReturn_proj outer (ContProj.push_same outer (BFrame.block rest) h) slot env functions noBottom
  exact stepA

/-- Convert the explicit witnesses of `advance_proj` to a step at a given successor. -/
theorem proj_of_advance {result : Option (Ty .value)} {before after : Scope} {scope : Scope} (outer : BCont scope)
    (env : Umgebung before) (block : BBlock result before after)
    {a b : BCont after} (h : ContProj outer a b) (status : BStatus)
    (functions : List BFunction) {nextA : BaseConfig}
    (stepA : advance env block a status functions = some nextA) :
    ∃ nextB : BaseConfig, advance env block b status functions = some nextB ∧
      ConfigProj outer nextA nextB := by
  obtain ⟨na, nb, ha, hb, hp⟩ := advance_proj outer env block h status functions
  have eq : na = nextA := Option.some.inj (ha.symm.trans stepA)
  subst na
  exact ⟨nb, hb, hp⟩

/-- Convert the witnesses of `enterBraced_proj` to a step at a given successor. -/
theorem proj_of_enterBraced {result : Option (Ty .value)} {before after : Scope} {scope : Scope} (outer : BCont scope)
    (block : BBlock result before after) {a b : BCont before} (h : ContProj outer a b)
    (env : Umgebung before) (status : BStatus) (functions : List BFunction)
    {nextA : BaseConfig}
    (stepA : enterBraced block a env status functions = some nextA) :
    ∃ nextB : BaseConfig, enterBraced block b env status functions = some nextB ∧
      ConfigProj outer nextA nextB := by
  obtain ⟨na, nb, ha, hb, hp⟩ := enterBraced_proj outer block h env status functions
  have eq : na = nextA := Option.some.inj (ha.symm.trans stepA)
  subst na
  exact ⟨nb, hb, hp⟩

/-- Entering a direct or indirect call pushes the caller's return frame on both continuations. -/
theorem enterDirect_proj {result : Option (Ty .value)} {scope callee : Scope} (outer : BCont scope)
    (fn : BFunction) (args : List (TypedExpr scope)) (callerEnv : Umgebung scope)
    (returnFrame : BFrame scope fn.parameters.reverse) {a b : BCont scope}
    (h : ContProj outer a b) (functions : List BFunction) {nextA : BaseConfig}
    (stepA : enterDirect (result := result) fn args callerEnv returnFrame a functions = some nextA) :
    ∃ nextB : BaseConfig,
      enterDirect (result := result) fn args callerEnv returnFrame b functions = some nextB ∧
      ConfigProj outer nextA nextB := by
  unfold enterDirect at stepA
  by_cases hbad : bindArgsFor callerEnv args fn.parameters = none
  · simp only [hbad, ↓reduceIte] at stepA
    cases stepA
    refine ⟨halt callerEnv b functions .ungueltigerWert, ?_, ?_⟩
    · unfold enterDirect
      simp only [hbad, ↓reduceIte]
    · exact ConfigProj.proj _ _ _ h
  · simp only [hbad, ↓reduceIte] at stepA
    obtain ⟨calleeEnv, hcallee⟩ := Option.ne_none_iff_exists'.mp hbad
    cases hbody : fn.body with
    | braces block =>
        simp only [hbody, hcallee, enterBraced, enterDirect] at stepA ⊢
        exact proj_of_enterBraced outer block
          (ContProj.push_same outer returnFrame h) calleeEnv .running functions stepA

/-- Entering a range iteration pushes the braced and next-index frames on both continuations. -/
theorem enterForIteration_proj {result : Option (Ty .value)} {scope : Scope} (outer : BCont scope)
    (binding : Binding) (rlo rhi start stop current : Int)
    (typeEq : binding.type = .int rlo rhi) (startLower : rlo ≤ start)
    (stopUpper : stop ≤ rhi) (fromStart : start ≤ current) (inside : current ≤ stop)
    (body : BBraced result (binding :: scope)) (env : Umgebung scope) {a b : BCont scope}
    (h : ContProj outer a b) (functions : List BFunction) {nextA : BaseConfig}
    (stepA : enterForIteration binding rlo rhi start stop current typeEq startLower stopUpper
      fromStart inside body env a functions = some nextA) :
    ∃ nextB : BaseConfig,
      enterForIteration binding rlo rhi start stop current typeEq startLower stopUpper
        fromStart inside body env b functions = some nextB ∧ ConfigProj outer nextA nextB := by
  unfold enterForIteration at stepA
  cases body with
  | braces block =>
      simp only [enterForIteration, enterBraced] at stepA ⊢
      exact proj_of_enterBraced outer block
        (ContProj.push_same outer (BFrame.braced [binding] (by rfl))
          (ContProj.push_same outer (BFrame.forLoop binding rlo rhi start stop current
            typeEq startLower stopUpper fromStart (BBraced.braces block)) h))
        (Umgebung.erweitere env binding _) .running functions stepA

/-- A variant-arm search pushes the same arm frames on both continuations. -/
theorem runVariantArms_proj {result : Option (Ty .value)} {scope : Scope} (outer : BCont scope)
    (index : Nat) (payload : Option Dynamisch) (env : Umgebung scope) (functions : List BFunction)
    {a b : BCont scope} (h : ContProj outer a b) (status : BStatus)
    {labels : List Identifier} {payloads : List (Option (Ty .value))} {allow : Bool}
    (arms : BVariantArms result scope allow labels payloads) {nextA : BaseConfig}
    (stepA : runVariantArms index payload env functions a status arms = some nextA) :
    ∃ nextB : BaseConfig, runVariantArms index payload env functions b status arms = some nextB ∧
      ConfigProj outer nextA nextB := by
  induction arms using BVariantArms.rec with
  | done => simp only [runVariantArms] at stepA; cases stepA
  | nullary _ _ body rest ih =>
      by_cases hi : index = 0
      · simp only [runVariantArms, hi] at stepA ⊢
        cases hbody : body with
        | braces block =>
            exact proj_of_enterBraced outer block h env status functions stepA
      · simp only [runVariantArms, hi] at stepA ⊢
        exact ih stepA
  | payload (type := armType) _ binder _ body rest ih =>
      by_cases hi : index = 0
      · simp only [runVariantArms, hi] at stepA
        cases payload with
        | none => cases stepA
        | some value =>
            rcases value with ⟨ty, widened⟩
            by_cases hty : ty = armType
            · simp only [hty, ↓reduceDIte] at stepA ⊢
              cases hbody : body with
              | braces block =>
                  exact proj_of_enterBraced outer block
                    (ContProj.push_same outer (BFrame.braced [payloadBinding binder armType] (by rfl)) h)
                    (Umgebung.erweitere env (payloadBinding binder armType)
                      (cast (congrArg Wert hty) widened)) .running functions stepA
            · simp only [hty, ↓reduceDIte] at stepA
              cases stepA
      · simp only [runVariantArms, hi] at stepA ⊢
        exact ih stepA
  | wildcard body _ _ =>
      cases hbody : body with
      | braces block =>
          simp only [runVariantArms, hbody] at stepA ⊢
          exact proj_of_enterBraced outer block h env status functions stepA

end Gabbro.Core.Base.Impl

end
