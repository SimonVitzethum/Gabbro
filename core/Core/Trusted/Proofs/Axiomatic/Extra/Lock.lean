module

public import Core.Trusted.Proofs.Axiomatic.Extra.Simple
public import Core.Trusted.Proofs.Axiomatic.Extra.Assemble
public import Core.Trusted.Proofs.Axiomatic.Extra.CrashChecks
import Mathlib.Tactic.IntervalCases

/-
  Executions of simple events, lock acquisitions and releases, and ticks keep the nineteen guarantees of B once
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
    ∀ j, j < guaranteeCount → (GuaranteeList (Execution.ofList evs dom) d (fun _ => none) recover o true)[j]! := by
  have hs : ∀ {i : Nat} {e : Ev}, (Execution.ofList evs dom).event i = some e → lockishEv e = true :=
    fun he => lockish_of h he
  intro j hj
  have hj' : j < 19 := hj
  interval_cases j
  · show (Execution.ofList evs dom).WellFormed
    exact hwf
  · show Spatial (Execution.ofList evs dom)
    refine ⟨⟨fun i hh e a du hi => ?_, fun i hh e hi => ?_⟩, fun i c a b d fa fb hi => ?_⟩ <;>
    · have := hs hi
      cases this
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
    · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi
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
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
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
    exact hld
  · show AskProvenance (Execution.ofList evs dom)
    intro i e a c m he hcite _
    rw [cites_of_lockish (hs he)] at hcite
    cases hcite
  · show ConstTime (Execution.ofList evs dom) d
    intro i c a b dur fa fb n hi
    have := hs hi
    cases this
  · show NoDownFlow (Execution.ofList evs dom)
    intro i c m ch r a hi
    have := hs hi
    cases a with
    | some _ => cases this
    | none =>
      change decide (m.label &&& ch = m.label) = true at this
      exact decide_eq_true_eq.mp this
  · show CryptoHygiene (Execution.ofList evs dom)
    refine ⟨fun i hh e a du hi => ?_, fun i c key nonce purpose algo du _ hi => ?_, fun i c key dest hi => ?_,
      fun i c a b dur fa fb hi => ?_, fun i c key dest j h e a d _ hi => ?_,
      fun i c key dest j c' a b dur fa fb _ hi => ?_,
      ⟨⟨fun i c key dest j c' hh hi => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩⟩ <;>
      (have := hs hi; cases this)
  · show Erasure (Execution.ofList evs dom) o
    refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_⟩ <;> (have := hs hi; cases this)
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
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, hp, -⟩ | ⟨_, _, _, _, _, hpdr⟩
  · have := lockish_of (dom := dom) h hi
    cases this
  · exact hlt
  · have := List.all_eq_true.mp hsp _ (mem_of_event hi)
    cases this
  · have := lockish_of (dom := dom) h hi
    cases this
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
  · exact hpdr.2.2.2.1

/-- Without a switch or a spawn, every context is in domain `0` at every event. -/
theorem domainAt_zero (h : lockishOk evs = true) (hsp : noSpawn evs = true) (c i : Nat) :
    (Execution.ofList evs dom).DomainAt c i (dom c) := by
  refine Or.inr ⟨fun s d' _shp _po hs => ?_, Or.inr ⟨fun s c0 d' hs _ => ?_, rfl⟩⟩
  · have := lockish_of h hs
    cases this
  · have := List.all_eq_true.mp hsp _ (mem_of_event hs)
    cases this

/-- A lock held for a tick of duration five. -/
def evsHoldLong : List Ev := [.lockAcquire 0 7 1, .tick 0 5 false, .lockRelease 0 7]

def xHoldLong : Execution := Execution.ofList evsHoldLong (fun _ => 0)

theorem xHoldLong_cases : ∀ i (e : Ev), xHoldLong.event i = some e →
    (i = 0 ∧ e = .lockAcquire 0 7 1) ∨ (i = 1 ∧ e = .tick 0 5 false) ∨ (i = 2 ∧ e = .lockRelease 0 7) := by
  intro i e h
  have h' : evsHoldLong[i]? = some e := h
  have hlt : i < 3 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · exact Or.inl ⟨rfl, (Option.some.inj h').symm⟩
  · exact Or.inr (Or.inl ⟨rfl, (Option.some.inj h').symm⟩)
  · exact Or.inr (Or.inr ⟨rfl, (Option.some.inj h').symm⟩)

theorem xHoldLong_noCrash : ∀ a b, ¬ xHoldLong.CrashBetween a b := by
  rintro a b ⟨k, hk, _⟩
  rcases hk with hk | hk <;> rcases xHoldLong_cases k _ hk with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

theorem xHoldLong_lockDiscipline : LockDiscipline xHoldLong := by
  refine ⟨fun i c l rank hi => ?_, fun i c l hi => ?_⟩
  · rcases xHoldLong_cases i _ hi with ⟨rfl, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
    · exact ⟨fun ⟨s, _, hpo, _⟩ => absurd hpo.1 (Nat.not_lt_zero s),
        fun s _ _ hpo => absurd hpo.1 (Nat.not_lt_zero s)⟩
    · cases heq
    · cases heq
  · rcases xHoldLong_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
    · cases heq
      refine ⟨0, 1, ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩, rfl, xHoldLong_noCrash 0 2, fun t h1 h2 ht => ?_⟩
      have ht1 : t = 1 := by have := h1.1; have := h2.1; omega
      subst ht1
      cases ht

theorem xHoldLong_lockExclusive : LockExclusive xHoldLong := by
  intro i j c c' l r r' hi hj hne
  rcases xHoldLong_cases i _ hi with ⟨rfl, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
  · rcases xHoldLong_cases j _ hj with ⟨rfl, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
    · exact (hne rfl).elim
    · cases heq
    · cases heq
  · cases heq
  · cases heq

def PHold : BParams := { BParams.neutral (some 0) (fun _ => none) (fun _ => true) with holdLimit := fun _ => some 0 }

theorem extraHold : ∀ j, j < 16 → j + 19 ≠ 24 → (bExtraList xHoldLong PHold).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_of rfl rfl _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl rfl rfl rfl | exact crashScoped_noCrash rfl
    | exact switchesDeclared_of rfl | exact (hne rfl).elim

theorem indepHold : (∀ j, j < bLegCount → j ≠ 24 → (bFullList xHoldLong PHold).getD j True) ∧
    ¬ (bFullList xHoldLong PHold).getD 24 True := by
  have hsw := lockish_sw_lt (evs := evsHoldLong) (dom := fun _ => 0) rfl rfl
  refine ⟨bFull_of (fun j hj _ => lockish_guarantees rfl _ _ rfl (ofList_wf _ _ hsw) xHoldLong_lockDiscipline
    xHoldLong_lockExclusive j hj) extraHold, fun h => ?_⟩
  have h' : HoldWithin xHoldLong (fun _ => some 0) := h
  have := (h' 0 0 7 1 0 rfl rfl).1 [1] (List.pairwise_singleton _ 1) (fun k hk => by
    rw [List.mem_singleton] at hk
    subst hk
    exact ⟨⟨_, 0, rfl, domainAt_zero rfl rfl 0 0, domainAt_zero rfl rfl 0 1⟩, by omega, xHoldLong_noCrash 0 1,
      fun j h1 h2 => absurd h2 (by omega)⟩)
  have h5 : ([1].map fun k => (xHoldLong.event k).elim 0 Ev.archDuration).sum = 5 := rfl
  omega

/-- One lock taken at rank one, released, and taken again at rank two. -/
def evsRank : List Ev := [.lockAcquire 0 7 1, .lockRelease 0 7, .lockAcquire 0 7 2]

def xRank : Execution := Execution.ofList evsRank (fun _ => 0)

theorem xRank_cases : ∀ i (e : Ev), xRank.event i = some e →
    (i = 0 ∧ e = .lockAcquire 0 7 1) ∨ (i = 1 ∧ e = .lockRelease 0 7) ∨ (i = 2 ∧ e = .lockAcquire 0 7 2) := by
  intro i e h
  have h' : evsRank[i]? = some e := h
  have hlt : i < 3 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · exact Or.inl ⟨rfl, (Option.some.inj h').symm⟩
  · exact Or.inr (Or.inl ⟨rfl, (Option.some.inj h').symm⟩)
  · exact Or.inr (Or.inr ⟨rfl, (Option.some.inj h').symm⟩)

theorem xRank_noCrash : ∀ a b, ¬ xRank.CrashBetween a b := by
  rintro a b ⟨k, hk, _⟩
  rcases hk with hk | hk <;> rcases xRank_cases k _ hk with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

theorem xRank_po01 : xRank.po 0 1 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem xRank_po12 : xRank.po 1 2 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem xRank_lockDiscipline : LockDiscipline xRank := by
  refine ⟨fun i c l rank hi => ?_, fun i c l hi => ?_⟩
  · rcases xRank_cases i _ hi with ⟨rfl, _⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩
    · exact ⟨fun ⟨s, _, hpo, _⟩ => absurd hpo.1 (Nat.not_lt_zero s),
        fun s _ _ hpo => absurd hpo.1 (Nat.not_lt_zero s)⟩
    · cases heq
    · cases heq
      refine ⟨fun ⟨s, _, hpo, hs, _, hno⟩ => ?_, fun s l' r' hpo hs _ => ?_⟩
      · have hs2 := hpo.1
        rcases xRank_cases s _ hs with ⟨rfl, _⟩ | ⟨_, heq⟩ | ⟨rfl, _⟩
        · exact hno 1 xRank_po01 xRank_po12 rfl
        · cases heq
        · omega
      · have hs2 := hpo.1
        rcases xRank_cases s _ hs with ⟨rfl, heq⟩ | ⟨_, heq⟩ | ⟨rfl, _⟩
        · cases heq
          omega
        · cases heq
        · omega
  · rcases xRank_cases i _ hi with ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩
    · cases heq
    · cases heq
      exact ⟨0, 1, xRank_po01, rfl, xRank_noCrash 0 1, fun t h1 h2 _ => absurd h2.1 (by have := h1.1; omega)⟩
    · cases heq

theorem xRank_lockExclusive : LockExclusive xRank := by
  intro i j c c' l r r' hi hj hne
  rcases xRank_cases i _ hi with ⟨rfl, hei⟩ | ⟨_, heq⟩ | ⟨rfl, hei⟩
  · rcases xRank_cases j _ hj with ⟨rfl, _⟩ | ⟨_, heq⟩ | ⟨rfl, hej⟩
    · exact (hne rfl).elim
    · cases heq
    · cases hei
      exact Or.inl ⟨1, rfl, Hb.po xRank_po01, Hb.po xRank_po12⟩
  · cases heq
  · rcases xRank_cases j _ hj with ⟨rfl, hej⟩ | ⟨_, heq⟩ | ⟨rfl, _⟩
    · cases hej
      exact Or.inr (Or.inl ⟨1, rfl, Hb.po xRank_po01, Hb.po xRank_po12⟩)
    · cases heq
    · exact (hne rfl).elim

def PRank : BParams := BParams.neutral (some 0) (fun _ => none) (fun _ => true)

theorem extraRank : ∀ j, j < 16 → j + 19 ≠ 31 → (bExtraList xRank PRank).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_of rfl rfl _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl rfl rfl rfl | exact crashScoped_noCrash rfl
    | exact switchesDeclared_of rfl | exact (hne rfl).elim

theorem indepRank : (∀ j, j < bLegCount → j ≠ 31 → (bFullList xRank PRank).getD j True) ∧
    ¬ (bFullList xRank PRank).getD 31 True := by
  have hsw := lockish_sw_lt (evs := evsRank) (dom := fun _ => 0) rfl rfl
  refine ⟨bFull_of (fun j hj _ => lockish_guarantees rfl _ _ rfl (ofList_wf _ _ hsw) xRank_lockDiscipline
    xRank_lockExclusive j hj) extraRank, fun h => ?_⟩
  have h' : LockRanked xRank := h
  have := h' 0 2 0 0 7 1 2 rfl rfl
  omega

end Gabbro.Core.Axiomatic
