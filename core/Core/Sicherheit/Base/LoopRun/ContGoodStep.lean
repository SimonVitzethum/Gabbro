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

/-- A step that does not expose a loop frame is good by the caller's own checked conditions. The
    premise covers the frame and core forms whose conditions are not yet in the invariant. -/
abbrev OtherStepGoodAussage : Prop :=
  ∀ (invs : (l : LoopSite) → LoopInv l) (functions : List BFunction) {c target : BaseConfig},
    ConfigGood invs functions c → BaseStep c target →
    (match c.rest with
     | .cons (.loop _ _ _ _) _ => False
     | .cons (.braced _ _) _ => False
     | .cons (.block _) _ => False
     | _ => True) →
    ConfigGood invs functions target

/-- Local step preservation for the loop and braced frames and for block frames in the handled
    core fragment. The remaining forms are covered by the explicit `OtherStepGoodAussage` premise. -/
def BaseStepGoodAussage : Prop :=
  ∀ (invs : (l : LoopSite) → LoopInv l) (functions : List BFunction) {c target : BaseConfig},
    (∀ (invs' : (l : LoopSite) → LoopInv l) (functions' : List BFunction)
        {c' target' : BaseConfig},
      ConfigGood invs' functions' c' → BaseStep c' target' →
      (match c'.rest with
       | .cons (.loop _ _ _ _) _ => False
       | .cons (.braced _ _) _ => False
       | .cons (.block _) _ => False
       | _ => True) →
      ConfigGood invs' functions' target') →
    (∀ (invs' : (l : LoopSite) → LoopInv l) (functions' : List BFunction)
        {c' target' : BaseConfig},
      ConfigGood invs' functions' c' → BaseStep c' target' →
      (match c'.rest with | .cons (.block _) _ => True | _ => False) →
      ConfigGood invs' functions' target') →
    ConfigGood invs functions c → BaseStep c target → ConfigGood invs functions target

theorem baseStep_good : BaseStepGoodAussage := by
  intro invs functions c target hother hcore hgood step k
  unfold BaseStep baseStep at step
  cases c with
  | mk env rest status fns =>
      cases status with
      | held _ =>
          change none = some target at step
          cases step
      | done _ =>
          change none = some target at step
          cases step
      | running =>
          cases k with
          | zero => trivial
          | succ k =>
              cases k with
              | zero => trivial
              | succ n =>
                  cases rest with
                  | nil =>
                      change none = some target at step
                      cases step
                  | cons frame outer =>
                      change some (stepFrameTotal env fns frame outer) = some target at step
                      injection step with htarget
                      have hstepOrig : BaseStep (mk env (BCont.cons frame outer) .running fns) target := by
                        simpa only [BaseStep, baseStep] using step
                      cases frame with
                      | braced bindings identity =>
                          subst target
                          exact contGood_braced_frame (n := Nat.succ n) bindings identity outer env
                            (hgood (Nat.succ (Nat.succ (Nat.succ n))))
                      | loop condition measure body remaining =>
                          subst target
                          have hg := contGood_loop_frame (n := Nat.succ n) condition measure body
                            remaining outer env (hgood (Nat.succ (Nat.succ (Nat.succ n))))
                          by_cases hcond : exprBool env condition = false
                          · simp only [stepFrameTotal, stepFrame, hcond, ↓reduceIte]
                            exact hg.2.2.2 hcond
                          · have hcondtrue : exprBool env condition = true := by
                              cases hbv : exprBool env condition
                              · exact False.elim (hcond hbv)
                              · exact hbv
                            simp only [stepFrameTotal, stepFrame, hcondtrue, Bool.not_true, ↓reduceIte]
                            by_cases hnext : measureValue env measure ≥ remaining
                            · simp only [hnext, ↓reduceIte]
                              trivial
                            · simp only [hnext, ↓reduceIte]
                              cases body with
                              | braces block =>
                                  simpa only [enterBraced] using hg.2.2.1
                      | block current =>
                          subst target
                          have hg := contGood_block_frame (n := Nat.succ n) current env outer
                            (hgood (Nat.succ (Nat.succ (Nat.succ n))))
                          cases hblock : current with
                          | done =>
                              simp only [stepFrameTotal, stepFrame, stepBlock, hblock]
                              simpa only [BlockGood.eq_def, Option.getD_some] using hg
                          | step stmt restBlock =>
                              simp only [stepFrameTotal, stepFrame, stepBlock, hblock]
                              exact hcore invs functions hgood (by
                                simpa only [BaseStep, baseStep] using step)
                      | forLoop binding rlo rhi start stop currentValue typeEq startLower stopUpper fromStart body =>
                          exact hother invs functions hgood
                            (show BaseStep (mk env (BCont.cons
                              (BFrame.forLoop binding rlo rhi start stop currentValue typeEq
                                startLower stopUpper fromStart body) outer) .running fns) target from by
                              simpa only [BaseStep, baseStep] using step) (by trivial)
                      | foreverLoop body =>
                          exact hother invs functions hgood
                            (show BaseStep (mk env (BCont.cons (BFrame.foreverLoop body) outer)
                              .running fns) target from by
                              simpa only [BaseStep, baseStep] using step) (by trivial)
                      | breakMark label loopEnv =>
                          exact hother invs functions hgood
                            (show BaseStep (mk env (BCont.cons (BFrame.breakMark label loopEnv) outer)
                              .running fns) target from by
                              simpa only [BaseStep, baseStep] using step) (by trivial)
                      | callReturnVoid callerEnv callerRest =>
                          exact hother invs functions hgood
                            (show BaseStep (mk env (BCont.cons (BFrame.callReturnVoid callerEnv callerRest) outer)
                              .running fns) target from by
                              simpa only [BaseStep, baseStep] using step) (by trivial)
                      | callReturnBind callerEnv binding block outerRest =>
                          exact hother invs functions hgood
                            (show BaseStep (mk env (BCont.cons
                              (BFrame.callReturnBind callerEnv binding block outerRest) outer)
                              .running fns) target from by
                              simpa only [BaseStep, baseStep] using step) (by trivial)

end Gabbro.Core.Base.Impl

end
