module

public import Core.Sicherheit.Base.LoopRun.ContGood

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! Single-step preservation of the continuation-indexed VC invariant. Every case is local to the
    stepped frame; the successor's invariant is read from the frame's own VC condition, never from
    a run of the program. -/

/-- A configuration is good when every depth of its continuation is good. -/
def ConfigGood (invs : (l : LoopSite) → LoopInv l) (functions : List BFunction)
    (c : BaseConfig) : Prop :=
  ∀ n, ContGood n invs functions c.rest c.env

theorem contGood_loop_head {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction}
    {n : Nat} {scope : Scope} {result : Option (Ty .value)}
    (condition : Expr scope .bool) (measure : Measure scope) (body : BBraced result scope)
    (remaining : Nat) (outer : BCont scope) (env : Umgebung scope)
    (h : ContGood (n + 2) invs functions
      (BCont.cons (BFrame.loop condition measure body remaining) outer) env) :
    invs (.while condition measure body) env := by
  rw [ContGood.eq_def] at h
  rw [FrameGood.eq_def] at h
  exact h.1

example {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction}
    {scope : Scope} (rest : BCont scope) (env : Umgebung scope) :
    ContGood 1 invs functions rest env =
      (match rest with | .nil => True | .cons frame outer => FrameGood 0 invs functions frame outer env) := by
  rw [ContGood.eq_def]

example {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction}
    {scope : Scope} (frame : BFrame scope scope) (rest : BCont scope) (env : Umgebung scope) :
    FrameGood 1 invs functions frame rest env =
      (match frame with | .loop condition measure body remaining =>
        invs (.while condition measure body) env ∧ measureValue env measure ≤ remaining ∧
        LoopBodyGood 0 invs functions condition measure body env rest ∧
        (exprBool env condition = false → ContGood 0 invs functions rest env) | _ => True) := by
  rw [FrameGood.eq_def]

/-- The invariant at the head of a loop frame is part of `FrameGood`. -/
theorem activeLoopsInv_of_configGood {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction}
    {c : BaseConfig} (h : ConfigGood invs functions c) : ActiveLoopsInv invs c := by
  have hc := h (Nat.succ (Nat.succ 0))
  cases hrest : c.rest with
  | nil => simp only [ActiveLoopsInv, hrest]
  | cons frame outer =>
      cases frame with
      | loop condition measure body remaining =>
          rw [hrest] at hc
          rw [ContGood.eq_def] at hc
          rw [FrameGood.eq_def] at hc
          simp only at hc
          simp only [ActiveLoopsInv, hrest]
          exact ⟨rfl, hc.1⟩
      | forLoop _ _ _ _ _ _ _ _ _ _ _ => simp only [ActiveLoopsInv, hrest]
      | foreverLoop _ => simp only [ActiveLoopsInv, hrest]
      | breakMark _ _ => simp only [ActiveLoopsInv, hrest]
      | callReturnVoid _ _ => simp only [ActiveLoopsInv, hrest]
      | callReturnBind _ _ _ _ => simp only [ActiveLoopsInv, hrest]
      | block _ => simp only [ActiveLoopsInv, hrest]
      | braced _ _ => simp only [ActiveLoopsInv, hrest]

end Gabbro.Core.Base.Impl

end
