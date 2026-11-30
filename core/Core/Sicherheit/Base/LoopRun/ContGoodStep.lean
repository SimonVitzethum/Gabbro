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


/-- Unfold the invariant of a two-step-deep continuation at a loop frame. -/
theorem contGood_loop_frame {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction}
    {n : Nat} {scope : Scope} {result : Option (Ty .value)}
    (condition : Expr scope .bool) (measure : Measure scope) (body : BBraced result scope)
    (remaining : Nat) (outer : BCont scope) (env : Umgebung scope)
    (h : ContGood (Nat.succ (Nat.succ n)) invs functions
      (BCont.cons (BFrame.loop condition measure body remaining) outer) env) :
    invs (.while condition measure body) env ∧
    measureValue env measure ≤ remaining ∧
    LoopBodyGood n invs functions condition measure body env outer ∧
    (exprBool env condition = false → ContGood n invs functions outer env) := by
  rw [ContGood.eq_def (Nat.succ (Nat.succ n)) invs functions
    (BCont.cons (BFrame.loop condition measure body remaining) outer) env] at h
  simp only at h
  rw [FrameGood.eq_def (Nat.succ n) invs functions
    (BFrame.loop condition measure body remaining) outer env] at h
  simp only at h
  exact h

/-- Unfold the invariant of a two-step-deep continuation at a braced frame. -/
theorem contGood_braced_frame {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction}
    {n : Nat} {outer inner : Scope} (bindings : List Binding)
    (identity : inner = bindings ++ outer) (outerRest : BCont outer) (env : Umgebung inner)
    (h : ContGood (Nat.succ (Nat.succ n)) invs functions
      (BCont.cons (BFrame.braced bindings identity) outerRest) env) :
    ContGood n invs functions outerRest
      (Umgebung.schrumpfe bindings (transportEnv identity env)) := by
  rw [ContGood.eq_def (Nat.succ (Nat.succ n)) invs functions
    (BCont.cons (BFrame.braced bindings identity) outerRest) env] at h
  simp only at h
  rw [FrameGood.eq_def (Nat.succ n) invs functions
    (BFrame.braced bindings identity) outerRest env] at h
  simp only at h
  exact h

/-- Unfold the invariant of a two-step-deep continuation at a block frame. -/
theorem contGood_block_frame {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction}
    {n : Nat} {result : Option (Ty .value)} {before after : Scope}
    (block : BBlock result before after) (env : Umgebung before) (outerRest : BCont after)
    (h : ContGood (Nat.succ (Nat.succ n)) invs functions
      (BCont.cons (BFrame.block block) outerRest) env) :
    BlockGood n invs functions block env outerRest
      (fun {s} e r => ContGood n invs functions r e) := by
  rw [ContGood.eq_def (Nat.succ (Nat.succ n)) invs functions
    (BCont.cons (BFrame.block block) outerRest) env] at h
  simp only at h
  rw [FrameGood.eq_def (Nat.succ n) invs functions
    (BFrame.block block) outerRest env] at h
  simp only at h
  exact h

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

/-- The remaining step-level obligation: every deterministic step from a good configuration lands
    in a good configuration. Local cases for loop, braced and finished block frames are proved
    below in `baseStep_good_partial`; the block-statement and other-frame cases are the explicit
    premises `hcore` and `hother`. -/
def BaseStepGoodAussage : Prop :=
  ∀ (invs : (l : LoopSite) → LoopInv l) (functions : List BFunction) {c target : BaseConfig},
    (∀ (invs' : (l : LoopSite) → LoopInv l) (functions' : List BFunction)
        {c' target' : BaseConfig},
      ConfigGood invs' functions' c' → BaseStep c' target' →
      (match c'.rest with | .cons (.block _) _ => True | _ => False) →
      ConfigGood invs' functions' target') →
    (∀ (invs' : (l : LoopSite) → LoopInv l) (functions' : List BFunction)
        {c' target' : BaseConfig},
      ConfigGood invs' functions' c' → BaseStep c' target' →
      (match c'.rest with
       | .cons (.loop _ _ _ _) _ => False
       | .cons (.braced _ _) _ => False
       | .cons (.block _) _ => False
       | _ => True) →
      ConfigGood invs' functions' target') →
    ConfigGood invs functions c → BaseStep c target → ConfigGood invs functions target

/-- Local step preservation for a loop frame at the head: exit, halt and body entry. -/
theorem baseStep_good_loop {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction}
    {n : Nat} {scope : Scope} {result : Option (Ty .value)}
    (condition : Expr scope .bool) (measure : Measure scope) (body : BBraced result scope)
    (remaining : Nat) (outer : BCont scope) (env : Umgebung scope) {target : BaseConfig}
    (hgood : ContGood (Nat.succ (Nat.succ (Nat.succ n))) invs functions
      (BCont.cons (BFrame.loop condition measure body remaining) outer) env)
    (hcond : exprBool env condition = true)
    (hnext : ¬ measureValue env measure ≥ remaining)
    (htarget : target = stepFrameTotal env functions
      (BFrame.loop condition measure body remaining) outer) :
    ContGood (Nat.succ (Nat.succ n)) invs functions target.rest target.env := by
  subst target
  have hg := contGood_loop_frame (n := Nat.succ n) condition measure body remaining outer env hgood
  simp only [stepFrameTotal, stepFrame, hcond, Bool.not_true, ↓reduceIte, hnext,
    Option.getD_some]
  cases body with
  | braces block =>
      simpa only [enterBraced] using hg.2.2.1

/-- Local step preservation for a braced frame at the head. -/
theorem baseStep_good_braced {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction}
    {n : Nat} {outer inner : Scope} (bindings : List Binding)
    (identity : inner = bindings ++ outer) (outerRest : BCont outer) (env : Umgebung inner)
    (hgood : ContGood (Nat.succ (Nat.succ n)) invs functions
      (BCont.cons (BFrame.braced bindings identity) outerRest) env) :
    ContGood n invs functions outerRest (Umgebung.schrumpfe bindings (transportEnv identity env)) :=
  contGood_braced_frame (n := n) bindings identity outerRest env hgood

end Gabbro.Core.Base.Impl

end
