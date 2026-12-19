module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Prob292Exec
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Prob292Acts
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed2.Prob290
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed2.Prob290Adv
public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.Draws
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.ProbB

/-!
  Against the probabilistic guarantees over B (NV:292, kinds `0` to `2`): the
  loop adversary over B extends the execution by one loop event at a time,
  never reaching a synchronising step and never ending, so after `2 * n`
  events context `0` has taken `n` acts without ending. The ending bound of
  kind `0`, the termination claim of kind `1` and the expected-steps bound
  of kind `2` all fail against it.
-/

/-- A deterministic adversary (no draw at any reached chain) reaches a chain
    of length `h.length + k` whose value is the expectation at depth `k`. -/
theorem expOfG_none_chain {X : Type} {rnd : List X → X → Option (List Nat)}
    {fill : List X → X → Nat → X} {A : List X → X} {f : List X → ℚ}
    (hrnd : ∀ h, ReachedG rnd fill A h → rnd h (A h) = none) :
    ∀ (k : Nat) (h : List X), ReachedG rnd fill A h →
      ∃ h', ReachedG rnd fill A h' ∧ h'.length = h.length + k ∧
        expOfG rnd fill A f k h = f h' := by
  intro k
  induction k with
  | zero =>
    intro h hr
    exact ⟨h, hr, by simp only [Nat.add_zero], by simp only [expOfG]⟩
  | succ k ih =>
    intro h hr
    have hstep : expOfG rnd fill A f (k + 1) h = expOfG rnd fill A f k (h ++ [A h]) := by
      simp only [expOfG, hrnd h hr]
    have hrstep : ReachedG rnd fill A (h ++ [A h]) := by
      have hstep' := ReachedG.step (rnd := rnd) (fill := fill) (A := A) 0
        (by rw [hrnd h hr]; exact drawable_none 0) hr
      rwa [hrnd h hr] at hstep'
    obtain ⟨h', hr', hlen, hval⟩ := ih (h ++ [A h]) hrstep
    refine ⟨h', hr', ?_, by rw [hstep, hval]⟩
    rw [hlen]
    simp only [List.length_append, List.length_singleton]
    exact Nat.add_right_comm _ _ _

/-- The loop adversary over B: extend the last execution by the next loop event. -/
def loopAdvB : AdversaryB :=
  fun h => prefixExec ((lastExec (fun _ => 0) h).size + 1)

theorem loopAdvB_eq {h : List Execution}
    (hlast : lastExec (fun _ => 0) h = prefixExec h.length) :
    loopAdvB h = prefixExec (h.length + 1) := by
  simp only [loopAdvB, hlast, prefixExec_size]

theorem loopAdvB_newEvent {h : List Execution}
    (hlast : lastExec (fun _ => 0) h = prefixExec h.length) :
    newEvent (fun _ => 0) h (loopAdvB h) = some (loopEv h.length) := by
  have hlt : (lastExec (fun _ => 0) h).size < (loopAdvB h).size := by
    simp only [hlast, loopAdvB_eq hlast, prefixExec_size]
    exact Nat.lt_succ_self _
  simp only [newEvent, hlt, ↓reduceIte]
  rw [loopAdvB_eq hlast, prefixExec_size]
  exact prefixExec_event (Nat.lt_succ_self _)

theorem loopAdvB_rndB_none {decl : Decl} {h : List Execution}
    (hlast : lastExec (fun _ => 0) h = prefixExec h.length) :
    rndB decl (fun _ => 0) h (loopAdvB h) = none := by
  simp only [rndB, loopAdvB_newEvent hlast]
  rcases loopEv_cases h.length with h1 | h1 <;> simp only [h1]

theorem loopAdvB_fillB {h : List Execution}
    (hlast : lastExec (fun _ => 0) h = prefixExec h.length) (d : Nat) :
    fillB (fun _ => 0) h (loopAdvB h) d = loopAdvB h := by
  simp only [fillB, loopAdvB_newEvent hlast]
  rcases loopEv_cases h.length with h1 | h1 <;> simp only [h1]

theorem loopAdvB_reached {decl : Decl} {h : List Execution}
    (hr : ReachedBF true decl (fun _ => 0) loopAdvB h) :
    (∀ x ∈ h, ∃ m, x = prefixExec m) ∧
      lastExec (fun _ => 0) h = prefixExec h.length := by
  have hrG : ReachedG (rndB decl (fun _ => 0)) (fillB (fun _ => 0)) loopAdvB h := hr
  clear hr
  induction hrG with
  | nil =>
    refine ⟨fun x hx => absurd hx List.not_mem_nil, rfl⟩
  | @step h0 d hd hpre ih =>
    obtain ⟨hmem, hlast⟩ := ih
    have hrnd := loopAdvB_rndB_none (decl := decl) hlast
    simp only [hrnd]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hmem x hx
      · simp only [List.mem_singleton] at hx
        exact ⟨h0.length + 1, by rw [hx]; exact loopAdvB_eq hlast⟩
    · simp only [lastExec, List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.getD_some]
      rw [loopAdvB_eq hlast]
      congr 1
      simp only [List.length_append, List.length_singleton]

theorem loopAdvB_rndB_none_of_reached {decl : Decl} {h : List Execution}
    (hr : ReachedBF true decl (fun _ => 0) loopAdvB h) :
    rndB decl (fun _ => 0) h (loopAdvB h) = none :=
  loopAdvB_rndB_none (loopAdvB_reached hr).2

/-- The loop adversary over B under either field value reaches the same chains: it never draws,
    so the field-dependent histories of the loop adversary are the prefix chains. -/
theorem loopAdvB_reachedBF {fresh : Bool} {decl : Decl} {h : List Execution}
    (hr : ReachedG (rndBF fresh decl (fun _ => 0)) (fillBF fresh (fun _ => 0)) loopAdvB h) :
    (∀ x ∈ h, ∃ m, x = prefixExec m) ∧
      lastExec (fun _ => 0) h = prefixExec h.length := by
  induction hr with
  | nil =>
    refine ⟨fun x hx => absurd hx List.not_mem_nil, rfl⟩
  | @step h0 d hd hpre ih =>
    obtain ⟨hmem, hlast⟩ := ih
    have hrnd : rndBF fresh decl (fun _ => 0) h0 (loopAdvB h0) = none := by
      cases fresh with
      | false => rfl
      | true => simp only [rndBF, loopAdvB_rndB_none hlast]
    simp only [hrnd]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hmem x hx
      · simp only [List.mem_singleton] at hx
        exact ⟨h0.length + 1, by rw [hx]; exact loopAdvB_eq hlast⟩
    · simp only [lastExec, List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.getD_some]
      rw [loopAdvB_eq hlast]
      congr 1
      simp only [List.length_append, List.length_singleton]

/-- Under either field value the loop adversary draws nothing on a reached chain. -/
theorem loopAdvB_rndBF_none_of_reached {fresh : Bool} {decl : Decl} {h : List Execution}
    (hr : ReachedG (rndBF fresh decl (fun _ => 0)) (fillBF fresh (fun _ => 0)) loopAdvB h) :
    rndBF fresh decl (fun _ => 0) h (loopAdvB h) = none := by
  have hlast := (loopAdvB_reachedBF hr).2
  cases fresh with
  | false => rfl
  | true => simp only [rndBF, loopAdvB_rndB_none hlast]

end Gabbro.Core.Goal.M1.RefNamed
