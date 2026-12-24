module

public import Core.Trusted.Proofs.Axiomatic.Extra.Checks
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
public import Core.Trusted.Proofs.Axiomatic.Required
public import Core.Trusted.Proofs.Axiomatic.NoRf
import Mathlib.Tactic.IntervalCases

/-
  Executions of simple events keep the nineteen guarantees of B: clauses, questions, spawns, sends that rest on
  no answer and keep their label within the channel (or are releases), and fences. No such event uses a
  handle, creates or ends a cell, takes a lock or crashes, so every guarantee holds of them but well-formedness,
  which holds once no spawn starts a context that has events of its own in the list.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A simple event: a clause, a question, a spawn, a send resting on no answer whose data stays within its
    channel or that is a release, or a fence. -/
def simpleEv : Ev → Bool
  | .clause .. => true
  | .ask .. => true
  | .spawn .. => true
  | .send _ m ch _ none => decide (m.label &&& ch = m.label)
  | .fence .. => true
  | _ => false

/-- No spawn starts a context that has an event in the list. -/
def spawnsFresh (evs : List Ev) : Bool := evs.all fun e => match e with
  | .spawn _ c' _ => evs.all fun f => !decide (f.ctx = c')
  | _ => true

/-- Every event of the list is simple, and no spawn starts a context with events. -/
def simpleOk (evs : List Ev) : Bool := evs.all simpleEv && spawnsFresh evs

/-- A simple event cites no answer. -/
theorem cites_of_simple {e : Ev} (h : simpleEv e = true) : e.cites = none := by
  cases e with
  | send c m ch r a =>
    cases a with
    | none => rfl
    | some _ => cases h
  | _ => first | rfl | cases h

variable {evs : List Ev} {dom : Ctx → Nat}

theorem simple_of (h : simpleOk evs = true) {i : Nat} {e : Ev} (he : (Execution.ofList evs dom).event i = some e) :
    simpleEv e = true :=
  List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ h).1 _ (mem_of_event he)

theorem simple_noSw (h : simpleOk evs = true) : ∀ i j, ¬ Sw (Execution.ofList evs dom) i j := by
  intro i j hs
  rcases hs with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, _⟩ | ⟨_, hh⟩ | ⟨c, c', d, e, _, hi, hj, hc, _⟩ |
    ⟨c, c', _shp, hi, _⟩ | ⟨_, ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, hp, -⟩ | ⟨_, _, _, hi, _, _⟩ |
    ⟨_, _, _, _, _, _, hi, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hi, -⟩
  · have := simple_of h hi
    cases this
  · rcases hh with ⟨_, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, hi, _⟩ | ⟨_, hi⟩ |
      ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ |
      ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩
    all_goals
      first
        | (have := simple_of (dom := dom) h hi; cases this)
        | (rcases hi with hi | hi <;> (have := simple_of (dom := dom) h hi; cases this))
  · have hf := List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ h).2 _ (mem_of_event hi)
    have := List.all_eq_true.mp hf _ (mem_of_event hj)
    rw [hc] at this
    simp only [decide_true, Bool.not_true, Bool.false_eq_true] at this
  · have := simple_of h hi
    cases this
  · have := simple_of h hi
    cases this
  · have := simple_of h hi
    cases this
  · have := simple_of h hi
    cases this
  · have := simple_of h hi
    cases this
  · have := simple_of h hi
    cases this
  · have := simple_of h hi
    cases this
  · have := simple_of h hp.1
    cases this
  · have := simple_of h hi
    cases this
  · have := simple_of h hi
    cases this
  · have := simple_of h hi
    cases this

/-- An execution of simple events keeps every one of the nineteen guarantees of B. -/
theorem simple_guarantees {o : Gabbro.Core.Ref.Ctx → Bool} (h : simpleOk evs = true) (d : Option Nat) (recover : (Nat → Nat) → Bool)
    (hcr : (evs.all fun e => !e.isCrash) = true) :
    ∀ j, j < guaranteeCount → (GuaranteeList (Execution.ofList evs dom) (fun ch => ch) d (fun _ => none) recover o true)[j]! := by
  have hs : ∀ {i : Nat} {e : Ev}, (Execution.ofList evs dom).event i = some e → simpleEv e = true :=
    fun he => simple_of h he
  intro j hj
  have hj' : j < 19 := hj
  interval_cases j
  · show (Execution.ofList evs dom).WellFormed
    exact ofList_wellFormed _ _ (simple_noSw h)
  · show Spatial (Execution.ofList evs dom)
    refine ⟨⟨fun i hh e a du hi => ?_, fun i hh e hi => ?_⟩, fun i c a b d fa fb told hi => ?_⟩ <;>
      (have := hs hi; cases this)
  · show Temporal (Execution.ofList evs dom)
    refine ⟨fun i ev c hh hi hu => ?_, fun i c key dest hi => ?_,
      fun i c key nl v purpose algo dur nf hi => ?_, fun f g base gen hf _ => ?_, fun a b base s1 s2 gen o1 o2 l1 l2 k1 k2 p1 p2
      ha _ => ?_, fun i l w hh e hi ha => ?_, fun i l hi => ?_, ⟨fun i hh e v hi => ?_, fun i hh e v w hi _ => ?_⟩⟩
    · have := hs hi
      cases ev <;> first | (cases this; done) | cases hu
    · have := hs hi
      cases this
    · have := hs hi
      cases this
    · rcases hf with ⟨_, _, _, _, hf, _⟩ | ⟨_, _, _, hf, _⟩ | ⟨_, _, _, hf, _⟩ <;>
        (have := hs hf; cases this)
    · rcases ha with ⟨_, _, _, _, ha⟩ | ⟨_, _, _, _, _, ha⟩ <;> have := hs ha <;> cases this
    · obtain ⟨ha, _, _, _, _⟩ := ha
      have := hs ha
      cases this
    · have := hs hi
      cases this
    · have := hs hi
      cases this
    · have := hs hi
      cases this
  · show Disjoint (Execution.ofList evs dom)
    refine ⟨?_, ?_⟩
    · intro a b s g o l k p ha
      rcases ha with ⟨_, _, _, _, ha⟩ | ⟨_, _, _, _, _, ha⟩ <;> have := hs ha <;> cases this
    · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha
      rcases ha with ⟨_, _, _, _, ha⟩ | ⟨_, _, _, _, _, ha⟩ <;> have := hs ha <;> cases this
  · show RaceFree (Execution.ofList evs dom)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi
    have := hs hi
    cases this
    · intro i j h e a d l w hh ee _ hdrain _ _ _
      have := hs hdrain
      cases this
    · intro i j l w hh ee h e a d hdrain _ _ _
      have := hs hdrain
      cases this
    · intro i j h e a d h' e' v w hi _ _ _ _
      have := hs hi
      cases this
    · intro i j h' e' v w h e a d hi _ _ _ _
      have := hs hi
      cases this
  · show Current (Execution.ofList evs dom)
    refine ⟨fun i hh e a du hi => ?_, fun i c m ch r a hi => ?_, fun i c d hh a shp hi => ?_⟩ <;>
      (have := hs hi; cases this)
  · show NoLeak (Execution.ofList evs dom)
    refine noLeak_of_held ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c hh shp hi
      have := hs hi
      cases this
    · intro i c l r shp hi
      have := hs hi
      cases this
    · intro i c d hh shp hi
      have := hs hi
      cases this
    · intro i c d l r shp hi
      have := hs hi
      cases this
    · intro i c₀ c hsx l r shp hi
      have := hs hi
      cases this
  · show Confined (Execution.ofList evs dom)
    intro i c d hh a shp hi
    have := hs hi
    cases this
  · show LockDiscipline (Execution.ofList evs dom)
    refine ⟨fun i c l rank hi => ?_, fun i c l hi => ?_⟩ <;> (have := hs hi; cases this)
  · show AskProvenance (Execution.ofList evs dom)
    intro i e a c m he hcite _
    rw [cites_of_simple (hs he)] at hcite
    cases hcite
  · show ConstTime (Execution.ofList evs dom) d
    intro i c a b dur fa fb told n hi
    have := hs hi
    cases this
  · show NoDownFlow (Execution.ofList evs dom) (fun ch => ch)
    intro i c m ch r a hi
    have := hs hi
    cases a with
    | some _ => cases this
    | none =>
      change decide (m.label &&& ch = m.label) = true at this
      exact decide_eq_true_eq.mp this
  · show CryptoHygiene (Execution.ofList evs dom)
    refine ⟨fun i hh e a du hi => ?_, fun i c key nonce purpose algo du _ hi => ?_, fun i c key dest hi => ?_,
      fun i c a b dur fa fb told hi => ?_, fun i c key dest j h e a d _ hi => ?_,
      fun i c key dest j c' a b dur fa fb _ hi => ?_,
      ⟨⟨fun i c key dest j c' hh hi => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩⟩ <;>
      (have := hs hi; cases this)
  · show Erasure (Execution.ofList evs dom) o
    refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_, fun i h hend => ?_, fun i h hend => ?_⟩
    · have := hs hi; cases this
    · have := hs hi; cases this
    · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;> (have := hs he; cases this)
    · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;> (have := hs he; cases this)
  · show BudgetsMet (Execution.ofList evs dom) (fun _ => none)
    intro d b hb
    cases hb
  · show Required (Execution.ofList evs dom)
    exact required_ofList _ _ (List.all_eq_true.mpr fun e he => by
      have := List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ h).1 e he
      cases e <;> first | rfl | cases this)
  · show CrashConsistent (Execution.ofList evs dom) recover true
    exact crash_ofList _ _ hcr
  · show LockExclusive (Execution.ofList evs dom)
    exact exclusive_ofList _ _ (List.all_eq_true.mpr fun e he => by
      have := List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ h).1 e he
      cases e <;> first | rfl | cases this)
  · show ReadsFromReal (Execution.ofList evs dom)
    exact readsFromReal_ofList _ _ (List.all_eq_true.mpr fun e he => by
      have := List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ h).1 e he
      cases e <;> first | rfl | cases this)

end Gabbro.Core.Axiomatic
