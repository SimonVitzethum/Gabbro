module

public import Core.Sicherheit.Base.LoopRun.ContGoodMono
public import Core.Sicherheit.Base.LoopRun.ContGoodStep

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! Per-step preservation of the continuation-indexed VC invariant. The successor's conditions are
    read off the source invariant at a shifted depth; depth monotonicity absorbs the shift. -/

/-- Popping a finished block frame preserves the invariant. -/
theorem configGood_block_done {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction}
    {result : Option (Ty .value)} {scope : Scope}
    (env : Umgebung scope) (outer : BCont scope)
    (hgood : ConfigGood invs functions
      (mk env (BCont.cons (BFrame.block (BBlock.done : BBlock result scope scope)) outer)
        .running functions)) :
    ConfigGood invs functions (mk env outer .running functions) := by
  intro m
  have h : ContGood (m + 2) invs functions
      (BCont.cons (BFrame.block (BBlock.done : BBlock result scope scope)) outer) env := by
    simpa only [mk] using hgood (m + 2)
  change ContGood m invs functions outer env
  rw [ContGood.eq_def (m + 2) invs functions
    (BCont.cons (BFrame.block (BBlock.done : BBlock result scope scope)) outer) env] at h
  simp only at h
  rw [FrameGood.eq_def (m + 1) invs functions
    (BFrame.block (BBlock.done : BBlock result scope scope)) outer env] at h
  simp only at h
  rw [BlockGood.eq_def m invs functions (BBlock.done : BBlock result scope scope) env outer] at h
  simp only at h
  cases m with
  | zero =>
      rw [ContGood.eq_def 0 invs functions outer env]
      trivial
  | succ _ => simpa only using h

/-- Popping a braced frame preserves the invariant. -/
theorem configGood_braced_pop {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction}
    {before after : Scope} (bindings : List Binding) (identity : after = bindings ++ before)
    (env : Umgebung after) (outer : BCont before)
    (hgood : ConfigGood invs functions
      (mk env (BCont.cons (BFrame.braced bindings identity) outer) .running functions)) :
    ConfigGood invs functions
      (mk (Umgebung.schrumpfe bindings (transportEnv identity env)) outer .running functions) := by
  intro m
  have h : ContGood (m + 2) invs functions
      (BCont.cons (BFrame.braced bindings identity) outer) env := by
    simpa only [mk] using hgood (m + 2)
  change ContGood m invs functions outer (Umgebung.schrumpfe bindings (transportEnv identity env))
  rw [ContGood.eq_def (m + 2) invs functions
    (BCont.cons (BFrame.braced bindings identity) outer) env] at h
  simp only at h
  rw [FrameGood.eq_def (m + 1) invs functions
    (BFrame.braced bindings identity) outer env] at h
  simp only at h
  cases m with
  | zero =>
      rw [ContGood.eq_def 0 invs functions outer
        (Umgebung.schrumpfe bindings (transportEnv identity env))]
      trivial
  | succ _ => simpa only using h

/-- Taking the false exit of a loop frame preserves the invariant. -/
theorem configGood_loop_false {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction}
    {result : Option (Ty .value)} {scope : Scope}
    (condition : Expr scope .bool) (measure : Measure scope) (body : BBraced result scope)
    (remaining : Nat) (outer : BCont scope) (env : Umgebung scope)
    (hgood : ConfigGood invs functions
      (mk env (BCont.cons (BFrame.loop condition measure body remaining) outer) .running functions))
    (hcond : exprBool env condition = false) :
    ConfigGood invs functions (mk env outer .running functions) := by
  intro m
  have h : ContGood (m + 2) invs functions
      (BCont.cons (BFrame.loop condition measure body remaining) outer) env := by
    simpa only [mk] using hgood (m + 2)
  change ContGood m invs functions outer env
  rw [ContGood.eq_def (m + 2) invs functions
    (BCont.cons (BFrame.loop condition measure body remaining) outer) env] at h
  simp only at h
  rw [FrameGood.eq_def (m + 1) invs functions
    (BFrame.loop condition measure body remaining) outer env] at h
  simp only at h
  rcases h with ⟨_, _, _, hexit, _⟩
  exact hexit hcond

/-- Hitting the loop measure bound preserves the invariant through the frame's halt condition. -/
theorem configGood_loop_halt {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction}
    {result : Option (Ty .value)} {scope : Scope}
    (condition : Expr scope .bool) (measure : Measure scope) (body : BBraced result scope)
    (remaining : Nat) (outer : BCont scope) (env : Umgebung scope) (reason : Abschluss)
    (hgood : ConfigGood invs functions
      (mk env (BCont.cons (BFrame.loop condition measure body remaining) outer) .running functions))
    (hcond : exprBool env condition = true)
    (heq : measureValue env measure = remaining) :
    ConfigGood invs functions (mk env outer (.held reason) functions) := by
  intro m
  have h : ContGood (m + 2) invs functions
      (BCont.cons (BFrame.loop condition measure body remaining) outer) env := by
    simpa only [mk] using hgood (m + 2)
  change ContGood m invs functions outer env
  rw [ContGood.eq_def (m + 2) invs functions
    (BCont.cons (BFrame.loop condition measure body remaining) outer) env] at h
  simp only at h
  rw [FrameGood.eq_def (m + 1) invs functions
    (BFrame.loop condition measure body remaining) outer env] at h
  simp only at h
  rcases h with ⟨_, _, _, _, hhalt⟩
  exact hhalt hcond heq

/-- Entering a loop body preserves the invariant: the successor's block condition is exactly the
    structural body condition carried by the loop frame at one greater depth. -/
theorem configGood_loop_enter {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction}
    {result : Option (Ty .value)} {scope : Scope}
    (condition : Expr scope .bool) (measure : Measure scope) (block : BBlock result scope scope)
    (remaining : Nat) (outer : BCont scope) (env : Umgebung scope)
    (hgood : ConfigGood invs functions
      (mk env (BCont.cons (BFrame.loop condition measure (BBraced.braces block) remaining)
        outer) .running functions)) :
    ∀ m, ContGood m invs functions
      (BCont.cons (BFrame.block block)
        (BCont.cons (BFrame.braced (BBlock.bindings block) (BBlock.bindings_append block))
          (BCont.cons (BFrame.loop condition measure (BBraced.braces block)
            (measureValue env measure)) outer))) env := by
  intro m
  cases m with
  | zero =>
      rw [ContGood.eq_def 0 invs functions _ env]
      trivial
  | succ m =>
      cases m with
      | zero =>
          rw [ContGood.eq_def (Nat.succ 0) invs functions _ env]
          simp only
          rw [FrameGood.eq_def 0 invs functions _ _ env]
          trivial
      | succ m =>
          have h : ContGood (m + 3) invs functions
              (BCont.cons (BFrame.loop condition measure (BBraced.braces block) remaining)
                outer) env := by
            simpa only [mk] using hgood (m + 3)
          rw [ContGood.eq_def (m + 3) invs functions
            (BCont.cons (BFrame.loop condition measure (BBraced.braces block) remaining)
              outer) env] at h
          simp only at h
          rw [FrameGood.eq_def (m + 2) invs functions
            (BFrame.loop condition measure (BBraced.braces block) remaining) outer env] at h
          simp only at h
          rcases h with ⟨_, _, hbody, _, _⟩
          rw [LoopBodyGood.eq_def (m + 1) invs functions condition measure
            (BBraced.braces block) env outer] at hbody
          simp only at hbody
          rw [ContGood.eq_def (m + 1 + 1) invs functions
            (BCont.cons (BFrame.block block)
              (BCont.cons (BFrame.braced (BBlock.bindings block) (BBlock.bindings_append block))
                (BCont.cons (BFrame.loop condition measure (BBraced.braces block)
                  (measureValue env measure)) outer))) env]
          simp only
          rw [FrameGood.eq_def (m + 1) invs functions (BFrame.block block)
            (BCont.cons (BFrame.braced (BBlock.bindings block) (BBlock.bindings_append block))
              (BCont.cons (BFrame.loop condition measure (BBraced.braces block)
                (measureValue env measure)) outer)) env]
          simp only
          simpa only using hbody

/-- A frame with no successor step leaves a configuration with an empty continuation, which is good
    at every depth. -/
theorem configGood_no_step {invs : (l : LoopSite) → LoopInv l} {functions : List BFunction}
    {scope : Scope} (env : Umgebung scope) (reason : Abschluss) :
    ConfigGood invs functions (mk env BCont.nil (.held reason) functions) := by
  intro m
  change ContGood m invs functions BCont.nil env
  cases m with
  | zero =>
      rw [ContGood.eq_def 0 invs functions BCont.nil env]
      trivial
  | succ m =>
      rw [ContGood.eq_def (Nat.succ m) invs functions BCont.nil env]
      simp only

end Gabbro.Core.Base.Impl

end
