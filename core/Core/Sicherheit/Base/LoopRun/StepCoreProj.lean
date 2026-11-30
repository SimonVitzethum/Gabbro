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
theorem runVariantArms_none_proj {result : Option (Ty .value)} {scope : Scope} (outer : BCont scope)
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
          · simp only [runVariantArms, hi, ↓reduceIte] at stepA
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
theorem proj_of_halt {result : Option (Ty .value)} {before after : Scope} {scope : Scope}
    (outer : BCont scope) (env : Umgebung before) (rest : BBlock result before after)
    {a b : BCont after} (h : ContProj outer a b) (functions : List BFunction) (reason : Abschluss)
    {nextA : BaseConfig} (stepA : halt env (restCont rest a) functions reason = nextA) :
    ∃ nextB : BaseConfig, halt env (restCont rest b) functions reason = nextB ∧
      ConfigProj outer nextA nextB := by
  subst nextA
  exact ⟨halt env (restCont rest b) functions reason, rfl,
    ConfigProj.proj _ _ _ (ContProj.push_same outer (BFrame.block rest) h)⟩

end Gabbro.Core.Base.Impl

end
