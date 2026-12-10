module

public import Core.Trusted.Proofs.Axiomatic.Extra.Simple
public import Core.Trusted.Proofs.Axiomatic.Extra.Assemble
import Mathlib.Tactic.IntervalCases

/-
  Executions of simple events, lock acquisitions and releases, and ticks keep the twenty guarantees of B once
  they are well formed and keep the lock discipline and mutual exclusion; two such executions break, one
  each, the hold limit and the one rank per lock while keeping every other leg.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A simple event, a lock taken or released, or a tick. -/
def lockishEv : Ev → Bool
  | .lockAcquire .. => true
  | .lockRelease .. => true
  | .tick .. => true
  | e => simpleEv e

/-- Every event of the list is simple, a lock step or a tick. -/
def lockishOk (evs : List Ev) : Bool := evs.all lockishEv

/-- A simple event, a lock step or a tick cites no answer. -/
theorem cites_of_lockish {e : Ev} (h : lockishEv e = true) : e.cites = none := by
  cases e with
  | send c m ch r a =>
    cases a with
    | none => rfl
    | some _ => cases h
  | _ => first | rfl | cases h

variable {evs : List Ev} {dom : Ctx → Nat}

theorem lockish_of (h : lockishOk evs = true) {i : Nat} {e : Ev}
    (he : (Execution.ofList evs dom).event i = some e) : lockishEv e = true :=
  List.all_eq_true.mp h _ (mem_of_event he)

theorem lockish_guarantees {o : Gabbro.Core.Ref.Ctx → Bool} (h : lockishOk evs = true) (d : Option Nat) (recover : (Nat → Nat) → Bool)
    (hcr : (evs.all fun e => !e.isCrash) = true) (hwf : (Execution.ofList evs dom).WellFormed)
    (hld : LockDiscipline (Execution.ofList evs dom)) (hex : LockExclusive (Execution.ofList evs dom)) :
    ∀ j, j < guaranteeCount → (GuaranteeList (Execution.ofList evs dom) d (fun _ => none) recover o)[j]! := by
  have hs : ∀ {i : Nat} {e : Ev}, (Execution.ofList evs dom).event i = some e → lockishEv e = true :=
    fun he => lockish_of h he
  intro j hj
  have hj' : j < 19 := hj
  interval_cases j
  · show (Execution.ofList evs dom).WellFormed
    exact hwf
  · show Spatial (Execution.ofList evs dom)
    refine ⟨fun i hh e a du hi => ?_, fun i c a b d fa fb hi => ?_⟩ <;>
    · have := hs hi
      cases this
  · show Temporal (Execution.ofList evs dom)
    refine ⟨fun i ev c hh hi hu => ?_, fun f g base gen hf _ => ?_, fun a b base s1 s2 gen o1 o2 l1 l2 k1 k2 p1 p2
      ha _ => ?_⟩
    · have := hs hi
      cases ev <;> first | (cases this; done) | cases hu
    · rcases hf with ⟨_, _, _, hf, _⟩ | ⟨_, _, hf, _⟩ | ⟨_, _, hf, _⟩ <;>
        (have := hs hf; cases this)
    · obtain ⟨_, _, _, ha⟩ := ha
      have := hs ha
      cases this
  · show Disjoint (Execution.ofList evs dom)
    intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha
    obtain ⟨_, _, _, ha⟩ := ha
    have := hs ha
    cases this
  · show RaceFree (Execution.ofList evs dom)
    intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi
    have := hs hi
    cases this
  · show Current (Execution.ofList evs dom)
    refine ⟨fun i hh e a du hi => ?_, fun i c m ch r a hi => ?_, fun i c d hh a hi => ?_⟩ <;>
      (have := hs hi; cases this)
  · show NoLeak (Execution.ofList evs dom)
    intro i c hh hi
    have := hs hi
    cases this
  · show Confined (Execution.ofList evs dom)
    intro i c d hh a hi
    have := hs hi
    cases this
