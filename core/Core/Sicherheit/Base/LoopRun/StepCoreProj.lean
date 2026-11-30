module

public import Core.Sicherheit.Base.LoopRun.BodyStep

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! Step commutation for every core construct. A step above the projected bottom pushes the same
    frames on both continuations; the two search operations need the corresponding no-bottom
    premise, which is supplied by the run-level no-read invariant. -/

/-- A variant-arm search that finds no arm on one side finds none on the other: arm selection
    depends only on the tag, payload and arm list, never on the continuation below it. -/
theorem runVariantArms_none_proj {result : Option (Ty .value)} {scope bottomScope : Scope} (outer : BCont bottomScope)
    (index : Nat) (payload : Option Dynamisch) (env : Umgebung scope) (functions : List BFunction)
    {a b : BCont scope} (h : ContProj outer a b) (status : BStatus)
    {labels : List Identifier} {payloads : List (Option (Ty .value))} {allow : Bool}
    (arms : Gabbro.Core.Base.BVariantArms result scope allow labels payloads)
    (stepA : runVariantArms index payload env functions a status arms = none) :
    runVariantArms index payload env functions b status arms = none := by
  match arms with
  | .done => exact stepA
  | .nullary _ _ body rest =>
      cases body with
      | braces block =>
          by_cases hi : index = 0
          · simp only [runVariantArms, hi, ↓reduceIte] at stepA ⊢
            cases stepA
          · simp only [runVariantArms, hi, ↓reduceIte] at stepA ⊢
            exact runVariantArms_none_proj outer (index - 1) payload env functions h status rest stepA
  | .payload (type := armType) _ binder _ body rest =>
      cases body with
      | braces block =>
          by_cases hi : index = 0
          · simp only [runVariantArms, hi, ↓reduceIte] at stepA ⊢
            cases payload with
            | none => exact stepA
            | some value =>
                rcases value with ⟨ty, widened⟩
                by_cases hty : ty = armType
                · simp only [hty, ↓reduceDIte] at stepA ⊢
                  cases stepA
                · simp only [hty, ↓reduceDIte] at stepA ⊢
          · simp only [runVariantArms, hi, ↓reduceIte] at stepA ⊢
            exact runVariantArms_none_proj outer (index - 1) payload env functions h status rest stepA
  | .wildcard body _ _ =>
      cases body with
      | braces block =>
          simp only [runVariantArms] at stepA ⊢
          cases stepA

/-- Projection of a halt at the rebuilt rest of a block. -/
theorem proj_of_halt {result : Option (Ty .value)} {before after bottomScope : Scope}
    (outer : BCont bottomScope) (env : Umgebung before) (rest : BBlock result before after)
    {a b : BCont after} (h : ContProj outer a b) (functions : List BFunction) (reason : Abschluss)
    {nextA : BaseConfig} (stepA : some (halt env (restCont rest a) functions reason) = some nextA) :
    ∃ nextB : BaseConfig, some (halt env (restCont rest b) functions reason) = some nextB ∧
      ConfigProj outer nextA nextB := by
  cases stepA
  exact ⟨halt env (restCont rest b) functions reason, rfl,
    ConfigProj.proj _ _ _ (ContProj.push_same outer (BFrame.block rest) h)⟩

/-- Every core form commutes with the continuation projection: a step above the projected bottom
    pushes the same frames on both sides. Break and return searches need the corresponding
    no-bottom premise. -/
theorem stepCore_proj {result : Option (Ty .value)} {before middle after bottomScope : Scope}
    (outer : BCont bottomScope)
    (env : Umgebung before) (functions : List BFunction) (form : BCore result before middle)
    (rest : BBlock result middle after) {a b : BCont after} (h : ContProj outer a b)
    (noBreak : ∀ (label : Identifier), seekBreak label functions outer = none)
    (noReturn : ∀ {rScope : Scope} (slot : Option Slot) (rEnv : Umgebung rScope),
      seekReturn slot rEnv functions outer = none)
    {nextA : BaseConfig} (stepA : stepCore env functions form rest a = some nextA) :
    ∃ nextB : BaseConfig, stepCore env functions form rest b = some nextB ∧
      ConfigProj outer nextA nextB := by
  cases form with
  | letImmutable name ordinary value =>
      simp only [stepCore] at stepA ⊢
      exact proj_of_advance outer _ rest h .running functions stepA
  | letMutable name ordinary written valid value fits =>
      simp only [stepCore] at stepA ⊢
      exact proj_of_advance outer _ rest h .running functions stepA
  | letMutableValue name ordinary value =>
      simp only [stepCore] at stepA ⊢
      exact proj_of_advance outer _ rest h .running functions stepA
  | assign ref visible writable value fits =>
      simp only [stepCore] at stepA ⊢
      by_cases hdiv : exprDividesByZero env value
      · simp only [hdiv, ↓reduceIte] at stepA ⊢
        exact proj_of_halt outer env rest h functions .ungueltigerWert stepA
      · simp only [hdiv, ↓reduceIte] at stepA ⊢
        exact proj_of_advance outer _ rest h .running functions stepA
  | assignField ref visible writable field index written value fits =>
      simp only [stepCore] at stepA ⊢
      by_cases hdiv : exprDividesByZero env value
      · simp only [hdiv, ↓reduceIte] at stepA ⊢
        exact proj_of_halt outer env rest h functions .ungueltigerWert stepA
      · simp only [hdiv, ↓reduceIte] at stepA ⊢
        exact proj_of_advance outer _ rest h .running functions stepA
  | ite condition yes no =>
      simp only [stepCore] at stepA ⊢
      by_cases hcond : exprBool env condition
      · cases yes with
        | braces block =>
            simp only [hcond, ↓reduceIte] at stepA ⊢
            exact proj_of_enterBraced outer block (ContProj.push_same outer (BFrame.block rest) h)
              env .running functions stepA
      · cases no with
        | braces block =>
            simp only [hcond, ↓reduceIte] at stepA ⊢
            exact proj_of_enterBraced outer block (ContProj.push_same outer (BFrame.block rest) h)
              env .running functions stepA
  | variantMatch value arms =>
      simp only [stepCore] at stepA ⊢
      by_cases hdiv : exprDividesByZero env value
      · simp only [hdiv, ↓reduceIte] at stepA ⊢
        exact proj_of_halt outer env rest h functions .ungueltigerWert stepA
      · simp only [hdiv, ↓reduceDIte, ↓reduceIte] at stepA ⊢
        cases hrun : runVariantArms (variantCase (variantCasesOf value)
          (by simpa only [variantCasesOf, variantValueType, Wert] using (value.wert env))).1
          (variantCase (variantCasesOf value)
          (by simpa only [variantCasesOf, variantValueType, Wert] using (value.wert env))).2
          env functions (restCont rest a) .running arms with
        | none =>
            have hnone := runVariantArms_none_proj outer _ _ env functions
              (ContProj.push_same outer (BFrame.block rest) h) .running arms hrun
            simp only [hrun, hnone] at stepA ⊢
            exact proj_of_halt outer env rest h functions .ungueltigerWert stepA
        | some next =>
            obtain ⟨nextB, hrunB, hp⟩ := runVariantArms_proj outer _ _ env functions
              (ContProj.push_same outer (BFrame.block rest) h) .running arms hrun
            simp only [hrun, hrunB] at stepA ⊢
            cases stepA
            exact ⟨nextB, rfl, hp⟩
  | optionMatch value binder ordinary someBranch noneBranch =>
      simp only [stepCore] at stepA ⊢
      cases hopt : optionPayload (value.wert env) with
      | some payload =>
          cases someBranch with
          | braces block =>
              simp only [hopt] at stepA ⊢
              exact proj_of_enterBraced outer block
                (ContProj.push_same outer (BFrame.braced [optionBinder binder payload] (by rfl))
                  (ContProj.push_same outer (BFrame.block rest) h))
                (Umgebung.erweitere env (optionBinder binder payload) payload) .running functions stepA
      | none =>
          cases noneBranch with
          | braces block =>
              simp only [hopt] at stepA ⊢
              exact proj_of_enterBraced outer block (ContProj.push_same outer (BFrame.block rest) h)
                env .running functions stepA
  | whileMeasure condition measure body =>
      simp only [stepCore] at stepA ⊢
      by_cases hcond : !(exprBool env condition)
      · simp only [hcond, ↓reduceIte] at stepA ⊢
        exact proj_of_advance outer _ rest h .running functions stepA
      · cases body with
        | braces block =>
            simp only [hcond, ↓reduceIte] at stepA ⊢
            exact proj_of_enterBraced outer block
              (ContProj.push_same outer
                (BFrame.loop condition measure (.braces block) (measureValue env measure))
                (ContProj.push_same outer (BFrame.block rest) h))
              env .running functions stepA
  | forRange name ordinary lo hi staticLo staticHi body =>
      simp only [stepCore] at stepA ⊢
      by_cases hinside : (lo.wert env).wert ≤ (hi.wert env).wert
      · simp only [hinside, ↓reduceDIte] at stepA ⊢
        cases body with
        | braces block =>
            exact enterForIteration_proj outer _ _ _ _ _ _ _ _ _ _ _ (.braces block) env
              (ContProj.push_same outer (BFrame.block rest) h) functions stepA
      · simp only [hinside, ↓reduceDIte] at stepA ⊢
        exact proj_of_advance outer _ rest h .running functions stepA
  | forever label body =>
      simp only [stepCore] at stepA ⊢
      cases body with
      | braces block =>
          cases label with
          | none =>
              simp only [runVariantArms] at stepA ⊢
              exact proj_of_enterBraced outer block
                (ContProj.push_same outer (BFrame.foreverLoop (.braces block))
                  (ContProj.push_same outer (BFrame.block rest) h))
                env .running functions stepA
          | some l =>
              simp only at stepA ⊢
              exact proj_of_enterBraced outer block
                (ContProj.push_same outer (BFrame.foreverLoop (.braces block))
                  (ContProj.push_same outer (BFrame.breakMark l env)
                    (ContProj.push_same outer (BFrame.block rest) h)))
                env .running functions stepA
  | callDirect callee =>
      simp only [stepCore] at stepA ⊢
      cases hfind : findFunction functions callee.name with
      | none =>
          simp only [hfind] at stepA ⊢
          exact proj_of_halt outer env rest h functions (.ungueltigerRuf callee.name) stepA
      | some fn =>
          simp only [hfind] at stepA ⊢
          exact enterDirect_proj outer fn callee.args env _ (ContProj.push_same outer (BFrame.block rest) h)
            functions stepA
  | callIndirect target args =>
      simp only [stepCore] at stepA ⊢
      cases hfn : functions[(target.wert env).wert.toNat]? with
      | none =>
          simp only [hfn] at stepA ⊢
          exact proj_of_halt outer env rest h functions .ungueltigerWert stepA
      | some fn =>
          simp only [hfn] at stepA ⊢
          exact enterDirect_proj outer fn args env _ (ContProj.push_same outer (BFrame.block rest) h)
            functions stepA
  | returnValue declared value fits =>
      simp only [stepCore] at stepA ⊢
      cases hseek : seekReturn (some ⟨_, Wert.widen (exprType value) _ fits (value.wert env)⟩)
          env functions (restCont rest a) with
      | none => cases hseek
      | some next =>
          obtain ⟨nextB, hseekB, hp⟩ := returnStep_proj outer env functions
            (some ⟨_, Wert.widen (exprType value) _ fits (value.wert env)⟩) rest
            (ContProj.push_same outer (BFrame.block rest) h) (noReturn _ _) (by simpa only [hseek])
          simp only [hseek, hseekB] at stepA ⊢
          cases stepA
          exact ⟨nextB, rfl, hp⟩
  | returnVoid declared =>
      simp only [stepCore] at stepA ⊢
      cases hseek : seekReturn none env functions (restCont rest a) with
      | none => cases hseek
      | some next =>
          obtain ⟨nextB, hseekB, hp⟩ := returnStep_proj outer env functions none rest
            (ContProj.push_same outer (BFrame.block rest) h) (noReturn _ _) (by simpa only [hseek])
          simp only [hseek, hseekB] at stepA ⊢
          cases stepA
          exact ⟨nextB, rfl, hp⟩
  | «break» label =>
      simp only [stepCore] at stepA ⊢
      cases hseek : seekBreak label functions (restCont rest a) with
      | none =>
          simp only [hseek] at stepA ⊢
          exact proj_of_halt outer env rest h functions (.ueberlauf (some label)) stepA
      | some next =>
          obtain ⟨nextB, hseekB, hp⟩ := breakStep_proj outer env functions label rest h
            (noBreak label) (by simpa only [hseek])
          simp only [hseek, hseekB] at stepA ⊢
          cases stepA
          exact ⟨nextB, rfl, hp⟩
  | letTuple pattern annotation checked value =>
      simp only [stepCore] at stepA ⊢
      cases hslots : prependSlots env (tupleNamedSlots pattern (tupleTypes value) (value.wert env))
          (pattern.bindings (tupleTypes value)) with
      | none =>
          simp only [hslots] at stepA ⊢
          cases stepA
          exact ⟨nextA, rfl, ConfigProj.same _⟩
      | some extended =>
          simp only [hslots] at stepA ⊢
          exact proj_of_advance outer _ rest h .running functions stepA
  | letOption mutable name ordinary carrier resolved value =>
      simp only [stepCore] at stepA ⊢
      exact proj_of_advance outer _ rest h .running functions stepA
  | bindCall name ordinary written valid call =>
      simp only [stepCore] at stepA ⊢
      cases hfind : findFunction functions call.name with
      | none =>
          simp only [hfind] at stepA ⊢
          cases stepA
          exact ⟨nextA, rfl, ConfigProj.same _⟩
      | some fn =>
          cases hbind : bindArgsFor env call.args fn.parameters with
          | none =>
              simp only [hfind, hbind] at stepA ⊢
              cases stepA
              exact ⟨nextA, rfl, ConfigProj.same _⟩
          | some calleeEnv =>
              cases fn.body with
              | braces block =>
                  simp only [hfind, hbind, enterBraced] at stepA ⊢
                  exact proj_of_enterBraced outer block
                    (ContProj.push_same outer _
                      (ContProj.push_same outer (BFrame.block rest) h))
                    calleeEnv .running functions stepA
  | returnOption declared initializer =>
      simp only [stepCore] at stepA ⊢
      cases hseek : seekReturn (some ⟨indexOptionType (initializerCount initializer),
          match initializer with
          | .absent => optionAbsent
          | .present expression fits =>
              optionPresent (Wert.widen (exprType expression) (indexType _) fits (expression.wert env))⟩)
          env functions (restCont rest a) with
      | none => cases hseek
      | some next =>
          obtain ⟨nextB, hseekB, hp⟩ := returnStep_proj outer env functions
            (some ⟨indexOptionType (initializerCount initializer),
              match initializer with
              | .absent => optionAbsent
              | .present expression fits =>
                  optionPresent (Wert.widen (exprType expression) (indexType _) fits (expression.wert env))⟩)
            rest (ContProj.push_same outer (BFrame.block rest) h) (noReturn _ _) (by simpa only [hseek])
          simp only [hseek, hseekB] at stepA ⊢
          cases stepA
          exact ⟨nextB, rfl, hp⟩
  | narrowElse source visible publicSource lower upper ordered failure =>
      simp only [stepCore] at stepA ⊢
      by_cases hinside : lower ≤ (env source).wert ∧ (env source).wert ≤ upper
      · simp only [hinside, ↓reduceDIte] at stepA ⊢
        exact proj_of_advance outer _ rest h .running functions stepA
      · cases failure with
        | void label =>
            simp only [hinside, ↓reduceDIte] at stepA ⊢
            cases hseek : seekReturn none env functions (restCont rest a) with
            | none => cases hseek
            | some next =>
                obtain ⟨nextB, hseekB, hp⟩ := returnStep_proj outer env functions none rest
                  (ContProj.push_same outer (BFrame.block rest) h) (noReturn _ _) (by simpa only [hseek])
                simp only [hseek, hseekB] at stepA ⊢
                cases stepA
                exact ⟨nextB, rfl, hp⟩
        | value label value fits =>
            simp only [hinside, ↓reduceDIte] at stepA ⊢
            cases hseek : seekReturn (some ⟨_, Wert.widen (exprType value) _ fits (value.wert env)⟩)
                env functions (restCont rest a) with
            | none => cases hseek
            | some next =>
                obtain ⟨nextB, hseekB, hp⟩ := returnStep_proj outer env functions
                  (some ⟨_, Wert.widen (exprType value) _ fits (value.wert env)⟩) rest
                  (ContProj.push_same outer (BFrame.block rest) h) (noReturn _ _) (by simpa only [hseek])
                simp only [hseek, hseekB] at stepA ⊢
                cases stepA
                exact ⟨nextB, rfl, hp⟩

end Gabbro.Core.Base.Impl

end
