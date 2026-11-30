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
    (h : ContGood (Nat.succ (Nat.succ n)) invs functions
      (BCont.cons (BFrame.loop condition measure body remaining) outer) env) :
    invs (.while condition measure body) env := by
  rw [ContGood.eq_def (Nat.succ (Nat.succ n)) invs functions (BCont.cons (BFrame.loop condition measure body remaining) outer) env] at h
  simp only at h
  rw [FrameGood.eq_def (Nat.succ n) invs functions (BFrame.loop condition measure body remaining) outer env] at h
  simp only at h
  exact h.1

theorem activeLoopsInv_of_configGood {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction}
    {c : BaseConfig} (h : ConfigGood invs functions c) : ActiveLoopsInv invs c := by
  cases hrest : c.rest with
  | nil => simp only [ActiveLoopsInv, hrest]
  | cons frame outer =>
      cases frame with
      | loop condition measure body remaining =>
          have hl := contGood_loop_head (n := 0) condition measure body remaining outer c.env
            (by simpa only [← hrest] using h 2)
          simp only [ActiveLoopsInv, hrest]
          exact ⟨trivial, hl⟩
      | forLoop _ _ _ _ _ _ _ _ _ _ _ => simp only [ActiveLoopsInv, hrest]
      | foreverLoop _ => simp only [ActiveLoopsInv, hrest]
      | breakMark _ _ => simp only [ActiveLoopsInv, hrest]
      | callReturnVoid _ _ => simp only [ActiveLoopsInv, hrest]
      | callReturnBind _ _ _ _ => simp only [ActiveLoopsInv, hrest]
      | block _ => simp only [ActiveLoopsInv, hrest]
      | braced _ _ => simp only [ActiveLoopsInv, hrest]

end Gabbro.Core.Base.Impl

end
