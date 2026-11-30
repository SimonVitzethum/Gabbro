module

public import Core.Sicherheit.Base.Impl.ActiveLoopsRun

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! Projection of a structured body run onto its nil-tail form. The frames below the loop frame are
    never read by a step above it; a search that stays above the loop frame finds the same mark in
    both continuations. -/

/-- `a` is `b` with the bottom continuation `outer` appended; `b` has bottom `nil`. -/
inductive ContProj {scope : Scope} (outer : BCont scope) :
    {s : Scope} → BCont s → BCont s → Prop where
  | bottom : ContProj outer (s := scope) outer BCont.nil
  | push {out inner : Scope} (frame : BFrame out inner) {a b : BCont out} :
      ContProj outer a b → ContProj outer (BCont.cons frame a) (BCont.cons frame b)

namespace ContProj

/-- Pushing the same frame preserves the projection. -/
theorem push_same {scope : Scope} (outer : BCont scope) {out inner : Scope}
    (frame : BFrame out inner) {a b : BCont out} (h : ContProj outer a b) :
    ContProj outer (BCont.cons frame a) (BCont.cons frame b) := .push frame h

end ContProj

/-- Two configurations are in step lockstep: either literally equal, or they have the same
    environment, status and table and their continuations are projected. -/
inductive ConfigProj {scope : Scope} (outer : BCont scope) : BaseConfig → BaseConfig → Prop where
  | same (c : BaseConfig) : ConfigProj outer c c
  | proj {s : Scope} (env : Umgebung s) (status : BStatus) (functions : List BFunction)
      {a b : BCont s} (h : ContProj outer a b) :
      ConfigProj outer (mk env a status functions) (mk env b status functions)

/-- A break search that stays above the bottom finds the same mark on both sides. -/
theorem seekBreak_proj {scope : Scope} (outer : BCont scope) {s : Scope} {a b : BCont s}
    (h : ContProj outer a b) (label : Identifier) (functions : List BFunction)
    (noBottom : seekBreak label functions outer = none)
    {nextA : BaseConfig} (foundA : seekBreak label functions a = some nextA) :
    ∃ nextB : BaseConfig, seekBreak label functions b = some nextB ∧
      ConfigProj outer nextA nextB := by
  induction h with
  | bottom =>
      simp only [noBottom] at foundA
      cases foundA
  | push frame rest ih =>
      cases frame with
      | breakMark found env =>
          by_cases same : found.val == label.val
          · simp only [seekBreak, if_pos same] at foundA ⊢
            cases foundA
            exact ⟨mk env _ .running functions, rfl, ConfigProj.proj _ _ _ _ rest⟩
          · simp only [seekBreak, if_neg same] at foundA ⊢
            exact ih foundA
      | block _ => simp only [seekBreak] at foundA ⊢; exact ih foundA
      | braced _ _ => simp only [seekBreak] at foundA ⊢; exact ih foundA
      | loop _ _ _ _ => simp only [seekBreak] at foundA ⊢; exact ih foundA
      | forLoop _ _ _ _ _ _ _ _ _ _ _ => simp only [seekBreak] at foundA ⊢; exact ih foundA
      | foreverLoop _ => simp only [seekBreak] at foundA ⊢; exact ih foundA
      | callReturnVoid _ _ => simp only [seekBreak] at foundA ⊢; exact ih foundA
      | callReturnBind _ _ _ _ => simp only [seekBreak] at foundA ⊢; exact ih foundA

/-- A return search that stays above the bottom finds the same return frame on both sides. -/
theorem seekReturn_proj {scope : Scope} (outer : BCont scope) {s : Scope} {a b : BCont s}
    (h : ContProj outer a b) (slot : Option Slot) (env : Umgebung s)
    (functions : List BFunction)
    (noBottom : seekReturn slot env functions outer = none)
    {nextA : BaseConfig} (foundA : seekReturn slot env functions a = some nextA) :
    ∃ nextB : BaseConfig, seekReturn slot env functions b = some nextB ∧
      ConfigProj outer nextA nextB := by
  induction h with
  | bottom =>
      simp only [noBottom] at foundA
      cases foundA
  | push frame rest ih =>
      cases frame with
      | callReturnVoid callerEnv callerRest =>
          simp only [seekReturn] at foundA ⊢
          cases foundA
          exact ⟨mk callerEnv callerRest .running functions, rfl, ConfigProj.same _⟩
      | callReturnBind callerEnv binding restBlock outerRest =>
          simp only [seekReturn] at foundA ⊢
          split at foundA
          · rename_i payload
            cases payload with
            | none =>
                simp only at foundA
                cases foundA
                exact ⟨halt callerEnv .nil functions .ungueltigerWert, rfl, ConfigProj.same _⟩
            | some value =>
                cases value with
                | mk ty widened =>
                    split at foundA
                    · rename_i eq
                      cases foundA
                      exact ⟨advance (Umgebung.erweitere callerEnv binding
                        (cast (congrArg Wert eq.symm) widened)) restBlock outerRest .running functions,
                        rfl, ConfigProj.same _⟩
                    · simp only at foundA
                      cases foundA
                      exact ⟨halt callerEnv .nil functions .ungueltigerWert, rfl, ConfigProj.same _⟩
          · simp only at foundA
            cases foundA
            exact ⟨halt callerEnv .nil functions .ungueltigerWert, rfl, ConfigProj.same _⟩
      | _ =>
          simp only [seekReturn] at foundA ⊢
          exact ih foundA

end Gabbro.Core.Base.Impl

end
