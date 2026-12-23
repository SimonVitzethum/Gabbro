module

public import Core.Trusted.Proofs.Axiomatic.Extra.Simple
public import Core.Trusted.Proofs.Axiomatic.Extra.Assemble
public import Core.Trusted.Proofs.Axiomatic.Extra.CrashChecks
public import Core.Trusted.Proofs.Axiomatic.Extra.New.PreemptSilent
import Mathlib.Tactic.IntervalCases

/-
  Executions of simple events, lock acquisitions and releases, and ticks keep the nineteen guarantees of B once
  they are well formed and keep the lock discipline and mutual exclusion; one such execution breaks the hold
  limit while keeping every other leg (the one rank per lock is broken in `Extra/Lock`).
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
    ∀ j, j < guaranteeCount → (GuaranteeList (Execution.ofList evs dom) (fun ch => ch) d (fun _ => none) recover o true)[j]! := by
  have hs : ∀ {i : Nat} {e : Ev}, (Execution.ofList evs dom).event i = some e → lockishEv e = true :=
    fun he => lockish_of h he
  intro j hj
  have hj' : j < 19 := hj
  interval_cases j
  · show (Execution.ofList evs dom).WellFormed
    exact hwf
  · show Spatial (Execution.ofList evs dom)
    refine ⟨⟨fun i hh e a du hi => ?_, fun i hh e hi => ?_⟩, fun i c a b d fa fb told hi => ?_⟩ <;>
    · have := hs hi; cases this
  · show Temporal (Execution.ofList evs dom)
    refine ⟨fun i ev c hh hi hu => ?_, fun i c key dest hi => ?_,
      fun i c key nl v purpose algo dur nf hi => ?_, fun f g base gen hf _ => ?_, fun a b base s1 s2 gen o1 o2 l1 l2 k1 k2 p1 p2
      ha _ => ?_, fun i l w hh e hi ha => ?_, fun i l hi => ?_, fun i hh e v hi => ?_,
      fun i hh e v w hi _ => ?_⟩
    · have := hs hi
      cases ev <;> first | (cases this; done) | cases hu
    · have := hs hi; cases this
    · have := hs hi; cases this
    · rcases hf with ⟨_, _, _, _, hf, _⟩ | ⟨_, _, _, hf, _⟩ | ⟨_, _, _, hf, _⟩ <;>
        (have := hs hf; cases this)
    · rcases ha with ⟨_, _, _, _, ha⟩ | ⟨_, _, _, _, _, ha⟩ <;> have := hs ha <;> cases this
    · obtain ⟨ha, _, _, _, _⟩ := ha
      have := hs ha
      cases this
    · have := hs hi; cases this
    · have := hs hi; cases this
    · have := hs hi; cases this
  · show Disjoint (Execution.ofList evs dom)
    refine ⟨?_, ?_⟩
    · intro a b s g o l k p ha
      rcases ha with ⟨_, _, _, _, ha⟩ | ⟨_, _, _, _, _, ha⟩ <;> have := hs ha <;> cases this
    · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha
      rcases ha with ⟨_, _, _, _, ha⟩ | ⟨_, _, _, _, _, ha⟩ <;> have := hs ha <;> cases this
  · show RaceFree (Execution.ofList evs dom)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi
      have := hs hi; cases this
    · intro i j h e a d l w hh ee _ hdrain _ _ _
      have := hs hdrain; cases this
    · intro i j l w hh ee h e a d hdrain _ _ _
      have := hs hdrain; cases this
    · intro i j h e a d h' e' v w _ hdrain _ _
      have := hs hdrain; cases this
    · intro i j h' e' v w h e a d hdrain _ _ _
      have := hs hdrain; cases this
  · show Current (Execution.ofList evs dom)
    refine ⟨fun i hh e a du hi => ?_, fun i c m ch r a hi => ?_, fun i c d hh a shp hi => ?_⟩ <;>
      (have := hs hi; cases this)
  · show NoLeak (Execution.ofList evs dom)
    refine noLeak_of_held ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c hh shp hi
      have := hs hi; cases this
    · intro i c l r shp hi
      have := hs hi; cases this
    · intro i c d hh shp hi
      have := hs hi; cases this
    · intro i c d l r shp hi
      have := hs hi; cases this
    · intro i c₀ c hsx l r shp hi
      have := hs hi; cases this
  · show Confined (Execution.ofList evs dom)
    intro i c d hh a shp hi
    have := hs hi; cases this
  · show LockDiscipline (Execution.ofList evs dom)
    exact hld
  · show AskProvenance (Execution.ofList evs dom)
    intro i e a c m he hcite _
    rw [cites_of_lockish (hs he)] at hcite
    cases hcite
  · show ConstTime (Execution.ofList evs dom) d
    intro i c a b dur fa fb told n hi
    have := hs hi; cases this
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
    refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_, fun i h hi => ?_,
      fun i h hi => ?_⟩
    · have := hs hi; cases this
    · have := hs hi; cases this
    · rcases hi with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        (have := hs he; cases this)
    · rcases hi with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        (have := hs he; cases this)
  · show BudgetsMet (Execution.ofList evs dom) (fun _ => none)
    intro d b hb
    cases hb
  · show Required (Execution.ofList evs dom)
    exact required_ofList _ _ (List.all_eq_true.mpr fun e he => by
      have := List.all_eq_true.mp h e he
      cases e <;> first | rfl | cases this)
  · show CrashConsistent (Execution.ofList evs dom) recover true
    exact crash_ofList _ _ hcr
  · show LockExclusive (Execution.ofList evs dom)
    exact hex
  · show ReadsFromReal (Execution.ofList evs dom)
    exact readsFromReal_ofList _ _ (List.all_eq_true.mpr fun e he => by
      have := List.all_eq_true.mp h e he
      cases e <;> first | rfl | cases this)

/-- No spawn. -/
def noSpawn (evs : List Ev) : Bool := evs.all fun e => match e with
  | .spawn .. => false
  | _ => true

/-- In an execution of simple events, lock steps and ticks without spawns, every synchronisation goes
    forward. -/
theorem lockish_sw_lt (h : lockishOk evs = true) (hsp : noSpawn evs = true) :
    ∀ i j, Sw (Execution.ofList evs dom) i j → i < j := by
  intro i j hs
  rcases hs with ⟨_, _, _, _, _, _, _, _, hi, _⟩ | ⟨hlt, _⟩ | ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, hi, _⟩ | ⟨hlt, _⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, hp, -⟩ | ⟨_, _, _, hi, _, _⟩ |
    ⟨_, _, _, _, _, _, hi, _, _, _⟩
  · have := lockish_of (dom := dom) h hi; cases this
  · exact hlt
  · have := List.all_eq_true.mp hsp _ (mem_of_event hi)
    cases this
  · have := lockish_of (dom := dom) h hi; cases this
  · exact hlt
  · have := lockish_of (dom := dom) h hi
    cases this
  · have := lockish_of (dom := dom) h hi
    cases this
  · have := lockish_of (dom := dom) h hi
    cases this
  · have := lockish_of (dom := dom) h hi
    cases this

  · have := lockish_of (dom := dom) h hp.1
    cases this
  · have := lockish_of (dom := dom) h hi; cases this
  · have := lockish_of (dom := dom) h hi; cases this

/-- Without a switch or a spawn, every context is in domain `0` at every event. -/
theorem domainAt_zero (h : lockishOk evs = true) (hsp : noSpawn evs = true) (c i : Nat) :
    (Execution.ofList evs dom).DomainAt c i (dom c) := by
  refine Or.inr ⟨fun s d' _shp _po hs => ?_, Or.inr ⟨fun s c0 d' hs _ => ?_, rfl⟩⟩
  · have := lockish_of h hs
    cases this
  · have := List.all_eq_true.mp hsp _ (mem_of_event hs)
    cases this

/-- A lock waited for, held for a tick of duration five, and released. -/
def evsHoldLong : List Ev := [.lockWait 0 7, .lockAcquire 0 7 1, .tick 0 5 false, .lockRelease 0 7]

def xHoldLong : Execution := Execution.ofList evsHoldLong (fun _ => 0)

theorem xHoldLong_cases : ∀ i (e : Ev), xHoldLong.event i = some e →
    (i = 0 ∧ e = .lockWait 0 7) ∨ (i = 1 ∧ e = .lockAcquire 0 7 1) ∨ (i = 2 ∧ e = .tick 0 5 false) ∨
      (i = 3 ∧ e = .lockRelease 0 7) := by
  intro i e h
  have h' : evsHoldLong[i]? = some e := h
  have hlt : i < 4 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · exact Or.inl ⟨rfl, (Option.some.inj h').symm⟩
  · exact Or.inr (Or.inl ⟨rfl, (Option.some.inj h').symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h').symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, (Option.some.inj h').symm⟩))

/-- Every event of the hold run is one of its four entries, read off the list. -/
theorem xHoldLong_cases' {i : Nat} {e : Ev} (h : (fun k => evsHoldLong[k]?) i = some e) :
    (i = 0 ∧ e = .lockWait 0 7) ∨ (i = 1 ∧ e = .lockAcquire 0 7 1) ∨ (i = 2 ∧ e = .tick 0 5 false) ∨
      (i = 3 ∧ e = .lockRelease 0 7) :=
  xHoldLong_cases i e h

theorem xHoldLong_noCrash : ∀ a b, ¬ xHoldLong.CrashBetween a b := by
  rintro a b ⟨k, hk, _⟩
  rcases hk with hk | hk <;>
    rcases xHoldLong_cases k _ hk with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The hold run has no synchronisation. -/
theorem xHoldLong_noSw : ∀ i j, ¬ Sw xHoldLong i j := by
  intro i j hs
  rcases hs with ⟨_, _, _, _, _, _, _, _, hi, _⟩ | ⟨hlt, hh⟩ | ⟨_, _, _, _, _, hi, _, _, _⟩ | ⟨_, _, _, hi, _⟩ |
    ⟨_, ⟨_, _, _, _, _, hj, _, _⟩ | ⟨_, _, _, _, _, _, hj⟩⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
      ⟨_, _, _, hp, -⟩ | ⟨_, _, _, hi, hj, _⟩ | ⟨_, _, _, _, _, _, hi, _, _, _⟩
  · rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases hh with ⟨_, _, _, _, hi, hj, _⟩ | ⟨_, _, _, _, _, _, hi, _, _⟩ | ⟨_, hj⟩ |
      ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ |
      ⟨hi, _⟩ | ⟨_, _, _, hi, hj⟩
    · rcases xHoldLong_cases' hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;>
        rcases xHoldLong_cases' hj with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq <;>
        cases heq2
      omega
    · rcases xHoldLong_cases' hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hj with hj | hj <;> (rcases xHoldLong_cases' hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
    · rcases xHoldLong_cases' hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xHoldLong_cases' hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xHoldLong_cases' hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hi with hi | hi <;> (rcases xHoldLong_cases' hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
    · rcases xHoldLong_cases' hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;>
        rcases xHoldLong_cases' hj with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq <;>
        cases heq2
      omega
  · rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xHoldLong_cases _ _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xHoldLong_cases _ _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xHoldLong_cases _ _ hp.1 with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

theorem xHoldLong_wf : xHoldLong.WellFormed := ofList_wellFormed _ _ xHoldLong_noSw

theorem xHoldLong_hb : ∀ a b, Hb xHoldLong a b → a < b := ofList_hb_lt xHoldLong_noSw

theorem xHoldLong_po01 : xHoldLong.po 0 1 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem xHoldLong_po13 : xHoldLong.po 1 3 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem xHoldLong_domainAt (c i : Nat) : xHoldLong.DomainAt c i 0 := by
  refine Or.inr ⟨fun s d' _shp _po hs => ?_, Or.inr ⟨fun s c0 d' hs _ => ?_, rfl⟩⟩ <;>
    (rcases xHoldLong_cases _ _ hs with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)

theorem xHoldLong_lockDiscipline : LockDiscipline xHoldLong := by
  refine ⟨fun i c l rank hi => ?_, fun i c l hi => ?_⟩
  · rcases xHoldLong_cases i _ hi with ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
    · cases heq
    · refine ⟨fun ⟨s, _, hpo, hs, _, _⟩ => ?_, fun s l' r' hpo hs _ => ?_⟩
      · rcases xHoldLong_cases s _ hs with ⟨_, heq2⟩ | ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
        · cases heq2
        · exact absurd hpo.1 (by omega)
        · cases heq2
        · cases heq2
      · rcases xHoldLong_cases s _ hs with ⟨_, heq2⟩ | ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
        · cases heq2
        · exact absurd hpo.1 (by omega)
        · cases heq2
        · cases heq2
    · cases heq
    · cases heq
  · rcases xHoldLong_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
      refine ⟨1, 1, xHoldLong_po13, rfl, xHoldLong_noCrash 1 3, fun t h1 h2 ht => ?_⟩
      have hlt1 : 1 < t := h1.1
      have hlt2 : t < 3 := h2.1
      have ht1 : t = 2 := by omega
      subst ht1
      cases ht

theorem xHoldLong_lockExclusive : LockExclusive xHoldLong := by
  intro i j c c' l r r' hi hj hne
  rcases xHoldLong_cases i _ hi with ⟨rfl, hei⟩ | ⟨rfl, hei⟩ | ⟨rfl, hei⟩ | ⟨rfl, hei⟩ <;>
    rcases xHoldLong_cases j _ hj with ⟨rfl, hej⟩ | ⟨rfl, hej⟩ | ⟨rfl, hej⟩ | ⟨rfl, hej⟩ <;>
    first
      | exact (hne rfl).elim
      | (cases hei; cases hej)
      | cases hei
      | cases hej
/-- The hold run keeps ticket order: its one acquisition follows its one wait. -/
theorem xHoldLong_lockFifo : LockFifo xHoldLong := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j c c' l hi hj hij
    rcases xHoldLong_cases i _ hi with ⟨rfl, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
    · rcases xHoldLong_cases j _ hj with ⟨rfl, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      · exact (hij rfl).elim
      · cases heq
      · cases heq
      · cases heq
    · cases heq
    · cases heq
    · cases heq
  · intro w₁ w₂ a₂ c₁ c₂ l r₂ h1 h2 hc _ _ _ _
    rcases xHoldLong_cases w₁ _ h1 with ⟨rfl, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
    · cases heq
      rcases xHoldLong_cases w₂ _ h2 with ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
      · cases heq2
        exact (hc rfl).elim
      · cases heq2
      · cases heq2
      · cases heq2
    · cases heq
    · cases heq
    · cases heq
  · intro a c l r ha
    rcases xHoldLong_cases a _ ha with ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
    · cases heq
    · cases heq
      refine ⟨0, rfl, Hb.po xHoldLong_po01, xHoldLong_noCrash 0 1, fun k r' hk hb => ?_⟩
      rcases xHoldLong_cases k _ hk with ⟨_, heq2⟩ | ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
      · cases heq2
      · intro hb2
        exact absurd (xHoldLong_hb 1 1 hb2) (by omega)
      · cases heq2
      · cases heq2
    · cases heq
    · cases heq
  · intro w₁ w₂ c l h1 h2 hb
    rcases xHoldLong_cases w₁ _ h1 with ⟨rfl, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
    · rcases xHoldLong_cases w₂ _ h2 with ⟨rfl, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      · exact absurd (xHoldLong_hb 0 0 hb) (by omega)
      · cases heq
      · cases heq
      · cases heq
    · cases heq
    · cases heq
    · cases heq

/-- The hold run keeps every one of the nineteen guarantees of B. -/
theorem xHoldLong_guarantees : ∀ j, j < guaranteeCount →
    (GuaranteeList xHoldLong (fun ch => ch) (some 0) (fun _ => none) (fun _ => true) (fun _ => false) true)[j]! := by
  intro j hj
  have hj' : j < 19 := hj
  interval_cases j
  · exact xHoldLong_wf
  · refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ rfl⟩
    · intro i h e a d hi
      rcases xHoldLong_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i h e hi
      rcases xHoldLong_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i ev c h hi hu
      rcases xHoldLong_cases i _ hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact (hu : False).elim
    · intro i c key dest hi
      rcases xHoldLong_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key nl v purpose algo dur nf hi
      rcases xHoldLong_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro f g base gen hf _
      rcases hf with ⟨c, h, d, shp, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
        (rcases xHoldLong_cases _ _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2)
    · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca _
      rcases hca with ⟨c, dur, ly, shp, heq⟩ | ⟨c, dur, ly, shp, cv, heq⟩ <;>
        (rcases xHoldLong_cases _ _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2)
    · intro i l w h e hi _
      rcases xHoldLong_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i l hi
      rcases xHoldLong_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i h e v hi
      rcases xHoldLong_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i h e v w hi _
      rcases xHoldLong_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_⟩
    · intro a b s g o l k p ha
      rcases ha with ⟨c, dur, ly, shp, heq⟩ | ⟨c, dur, ly, shp, cv, heq⟩ <;>
        (rcases xHoldLong_cases _ _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2)
    · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha _
      rcases ha with ⟨c, dur, ly, shp, heq⟩ | ⟨c, dur, ly, shp, cv, heq⟩ <;>
        (rcases xHoldLong_cases _ _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi
      rcases xHoldLong_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h e a d l w hh ee _ hdrain _ _ _
      rcases xHoldLong_cases j _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j l w hh ee h e a d hdrain _ _ _
      rcases xHoldLong_cases i _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h e a d h' e' v w _ hdrain _ _
      rcases xHoldLong_cases j _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h' e' v w h e a d hdrain _ _ _
      rcases xHoldLong_cases i _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨fun i h e a d hi => ?_, fun i c m ch r a hi => ?_, fun i c d h a shp hi => ?_⟩ <;>
      (rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h shp hi _
      rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l r shp hi
      rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h shp hi _
      rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d l r shp hi
      rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c₀ c hs l r shp hi
      rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d h a shp hi
    rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact xHoldLong_lockDiscipline
  · intro i e a c m he hcite _
    rcases xHoldLong_cases _ _ he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hcite
  · intro i c a b dur fa fb told n hi _
    rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩
    · intro i h e a d hi n size owner label purpose hc
      rcases hc with ⟨c, dur, _, _, hn⟩ | ⟨c, dur, _, _, _, hn⟩ <;>
        (rcases xHoldLong_cases n _ hn with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
    · intro i c key nonce purpose algo d nf hi
      rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest hi
      rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c a b dur fa fb told hct
      rcases xHoldLong_cases _ _ hct with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest hi
      rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i hi
      rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i hi
      rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_, fun i h hi => ?_,
      fun i h hi => ?_⟩
    · rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xHoldLong_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hi with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        (rcases xHoldLong_cases _ _ he with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
    · rcases hi with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        (rcases xHoldLong_cases _ _ he with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
  · intro d b hb
    cases hb
  · exact required_ofList _ _ rfl
  · exact crash_ofList _ _ rfl
  · exact xHoldLong_lockExclusive
  · exact readsFromReal_ofList _ _ rfl

def PHold : BParams := { BParams.neutral (some 0) (fun _ => none) (fun _ => true) with holdLimit := fun _ => some 0 }

theorem extraHold : ∀ j, j < 20 → j + 19 ≠ 24 → (bExtraList xHoldLong PHold).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_of rfl rfl _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ (Nat.le_of_ble_eq_true rfl) | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl rfl rfl rfl | exact crashScoped_noCrash rfl
    | exact switchesDeclared_of rfl | exact faithfulB_of rfl | exact joinEnded_of rfl
    | exact xHoldLong_lockFifo | exact preemptSilent_of_noPreempt xHoldLong_wf rfl | exact (hne rfl).elim

theorem indepHold : (∀ j, j < bLegCount → j ≠ 24 → (bFullList xHoldLong PHold).getD j True) ∧
    ¬ (bFullList xHoldLong PHold).getD 24 True := by
  refine ⟨bFull_of (fun j hj _ => xHoldLong_guarantees j hj) extraHold, fun h => ?_⟩
  have h' : HoldWithin xHoldLong (fun _ => some 0) := h
  have := (h' 1 0 7 1 0 rfl rfl).1 [2] (List.pairwise_singleton _ 2) (fun k hk => by
    rw [List.mem_singleton] at hk
    subst hk
    exact ⟨⟨_, 0, rfl, xHoldLong_domainAt 0 1, xHoldLong_domainAt 0 2⟩, by omega, xHoldLong_noCrash 1 2,
      fun j h1 h2 => absurd h2 (by omega)⟩)
  have h5 : ([2].map fun k => (xHoldLong.event k).elim 0 Ev.archDuration).sum = 5 := rfl
  omega

end Gabbro.Core.Axiomatic
