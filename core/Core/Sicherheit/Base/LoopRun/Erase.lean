module

public import Core.Sicherheit.Base.LoopRun.BodyStep

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! Erasure of the bottom continuation of a body run. Frames that store their own caller
    continuation are erased recursively, so a step of an erased configuration is the erasure of the
    original step even across calls. -/

mutual

/-- Replace the bottom continuation of a structured stack by `nil`. -/
def eraseCont {scope : Scope} : BCont scope → BCont scope
  | .nil => .nil
  | .cons frame rest => .cons (eraseFrame frame) (eraseCont rest)

/-- Erase the continuations stored inside a call-return frame. -/
def eraseFrame {outer inner : Scope} (frame : BFrame outer inner) : BFrame outer inner :=
  match frame with
  | .block current => .block current
  | .braced bindings identity => .braced bindings identity
  | .loop condition measure body remaining => .loop condition measure body remaining
  | .forLoop binding rlo rhi start stop current typeEq startLower stopUpper fromStart body =>
      .forLoop binding rlo rhi start stop current typeEq startLower stopUpper fromStart body
  | .foreverLoop body => .foreverLoop body
  | .breakMark label env => .breakMark label env
  | .callReturnVoid callerEnv callerRest => .callReturnVoid callerEnv (eraseCont callerRest)
  | .callReturnBind callerEnv binding rest outerRest =>
      .callReturnBind callerEnv binding rest (eraseCont outerRest)

end

def contDepth {scope : Scope} : BCont scope → Nat
  | .nil => 0
  | .cons _ rest => contDepth rest + 1

/-- Erase the continuation of a configuration. -/
def eraseConfig (c : BaseConfig) : BaseConfig :=
  mk c.env (eraseCont c.rest) c.status c.functions

theorem eraseCont_restCont {result : Option (Ty .value)} {before after : Scope}
    (block : BBlock result before after) (outer : BCont after) :
    eraseCont (restCont block outer) = restCont block (eraseCont outer) := rfl

theorem advance_erase {result : Option (Ty .value)} {before after : Scope}
    (env : Umgebung before) (block : BBlock result before after) (outer : BCont after)
    (status : BStatus) (functions : List BFunction) :
    Option.map eraseConfig (advance env block outer status functions) =
      advance env block (eraseCont outer) status functions := rfl

theorem enterBraced_erase {result : Option (Ty .value)} {before after : Scope}
    (block : BBlock result before after) (below : BCont before) (env : Umgebung before)
    (status : BStatus) (functions : List BFunction) :
    Option.map eraseConfig (enterBraced block below env status functions) =
      enterBraced block (eraseCont below) env status functions := rfl

theorem halt_erase {scope : Scope} (env : Umgebung scope) (rest : BCont scope)
    (functions : List BFunction) (reason : Abschluss) :
    some (eraseConfig (halt env rest functions reason)) =
      some (halt env (eraseCont rest) functions reason) := rfl

theorem mkNil_erase {scope : Scope} (env : Umgebung scope) (status : BStatus)
    (functions : List BFunction) :
    eraseConfig (mk env .nil status functions) = mk env .nil status functions := rfl

/-- A break search commutes with erasure: break marks are unchanged, and the returned continuation
    is erased. -/
theorem seekBreak_erase (label : Identifier) (functions : List BFunction) {scope : Scope}
    (cont : BCont scope) :
    Option.map eraseConfig (seekBreak label functions cont) = seekBreak label functions (eraseCont cont) := by
  generalize hs : contDepth cont = n
  revert scope
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro scope cont hs
      cases cont with
      | nil => rfl
      | cons frame rest =>
          have hlt : contDepth rest < n := by
            rw [← hs]
            simp only [contDepth]
            omega
          cases frame with
          | breakMark found env =>
              by_cases same : found.val == label.val
              · simp only [seekBreak, eraseCont, eraseFrame, if_pos same, Option.map_some]
                rfl
              · simpa only [seekBreak, eraseCont, eraseFrame, if_neg same, Option.map_some] using
                  (ih (contDepth rest) hlt rest rfl)
          | block current =>
              simpa only [seekBreak, eraseCont, eraseFrame, Option.map_some] using
                (ih (contDepth rest) hlt rest rfl)
          | braced bindings identity =>
              simpa only [seekBreak, eraseCont, eraseFrame, Option.map_some] using
                (ih (contDepth rest) hlt rest rfl)
          | loop condition measure body remaining =>
              simpa only [seekBreak, eraseCont, eraseFrame, Option.map_some] using
                (ih (contDepth rest) hlt rest rfl)
          | forLoop binding rlo rhi start stop current typeEq startLower stopUpper fromStart body =>
              simpa only [seekBreak, eraseCont, eraseFrame, Option.map_some] using
                (ih (contDepth rest) hlt rest rfl)
          | foreverLoop body =>
              simpa only [seekBreak, eraseCont, eraseFrame, Option.map_some] using
                (ih (contDepth rest) hlt rest rfl)
          | callReturnVoid callerEnv callerRest =>
              simpa only [seekBreak, eraseCont, eraseFrame, Option.map_some] using
                (ih (contDepth rest) hlt rest rfl)
          | callReturnBind callerEnv binding block outerRest =>
              simpa only [seekBreak, eraseCont, eraseFrame, Option.map_some] using
                (ih (contDepth rest) hlt rest rfl)

/-- A return search commutes with erasure: the call-return frames are erased in step. -/
theorem seekReturn_erase {cScope rScope : Scope} (slot : Option Slot) (env : Umgebung cScope)
    (functions : List BFunction) (cont : BCont rScope) :
    Option.map eraseConfig (seekReturn slot env functions cont) =
      seekReturn slot env functions (eraseCont cont) := by
  generalize hs : contDepth cont = n
  revert rScope
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro rScope cont hs
      cases cont with
      | nil =>
          simp only [eraseCont, seekReturn, Option.map_some]
          rfl
      | cons frame rest =>
          have hlt : contDepth rest < n := by
            rw [← hs]
            simp only [contDepth]
            omega
          cases frame with
          | callReturnVoid callerEnv callerRest =>
              simp only [eraseCont, eraseFrame, seekReturn, Option.map_some]
              rfl
          | callReturnBind callerEnv binding block outerRest =>
              cases slot with
              | none =>
                  simp only [eraseCont, eraseFrame, seekReturn, Option.map_some]
                  rfl
              | some payload =>
                  rcases payload with ⟨ty, value⟩
                  by_cases hty : ty = binding.type
                  · simp only [eraseCont, eraseFrame, seekReturn, hty, ↓reduceDIte, ↓reduceIte]
                    exact advance_erase _ _ _ _ _
                  · simp only [eraseCont, eraseFrame, seekReturn, hty, ↓reduceDIte, ↓reduceIte,
                      Option.map_some]
                    rfl
          | breakMark label loopEnv =>
              simpa only [eraseCont, eraseFrame, seekReturn, Option.map_some] using
                (ih (contDepth rest) hlt rest rfl)
          | block current =>
              simpa only [eraseCont, eraseFrame, seekReturn, Option.map_some] using
                (ih (contDepth rest) hlt rest rfl)
          | braced bindings identity =>
              simpa only [eraseCont, eraseFrame, seekReturn, Option.map_some] using
                (ih (contDepth rest) hlt rest rfl)
          | loop condition measure body remaining =>
              simpa only [eraseCont, eraseFrame, seekReturn, Option.map_some] using
                (ih (contDepth rest) hlt rest rfl)
          | forLoop binding rlo rhi start stop current typeEq startLower stopUpper fromStart body =>
              simpa only [eraseCont, eraseFrame, seekReturn, Option.map_some] using
                (ih (contDepth rest) hlt rest rfl)
          | foreverLoop body =>
              simpa only [eraseCont, eraseFrame, seekReturn, Option.map_some] using
                (ih (contDepth rest) hlt rest rfl)

end Gabbro.Core.Base.Impl

end
