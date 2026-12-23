module

public import Core.Trusted.Proofs.Axiomatic.Extra.Assemble
public import Core.Trusted.Proofs.Axiomatic.Extra.CrashChecks
import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.Axiomatic.Extra.New.PreemptSilent

/-
  Six legs of B beyond the nineteen guarantees, each broken by an execution of simple events that keeps every
  other leg: a clause that fails, a release not declared, a send off its protocol, a send beyond the reach of
  its context, a question asked twice in one start, and a spawn of context `0`.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A clause that does not hold. -/
def evsClause : List Ev := [.clause 0 false]

def xClause : Execution := Execution.ofList evsClause (fun _ => 0)

def PClause : BParams := BParams.neutral (some 0) (fun _ => none) (fun _ => true)

theorem extraClause : ∀ j, j < 20 → j + 19 ≠ 21 → (bExtraList xClause PClause).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_of rfl rfl _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ (Nat.le_of_ble_eq_true rfl) | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl rfl rfl rfl | exact crashScoped_noCrash rfl
    | exact switchesDeclared_of rfl | exact faithfulB_of rfl | exact joinEnded_of rfl
    | exact lockFifo_of rfl | exact preemptSilent_of_noPreempt (ofList_wellFormed _ _ (simple_noSw rfl)) rfl | exact (hne rfl).elim

theorem indepClause : (∀ j, j < bLegCount → j ≠ 21 → (bFullList xClause PClause).getD j True) ∧
    ¬ (bFullList xClause PClause).getD 21 True := by
  refine ⟨bFull_of (fun j hj _ => simple_guarantees rfl _ _ rfl j hj) extraClause, fun h => ?_⟩
  have h' : ClausesKept xClause := h
  exact Bool.false_ne_true (h' 0 0 false rfl)

/-- A release on a channel its context may not release on. -/
def evsRelease : List Ev := [.send 0 ⟨0, 0, 0⟩ 0 true none]

def xRelease : Execution := Execution.ofList evsRelease (fun _ => 0)

def PRelease : BParams := { BParams.neutral (some 0) (fun _ => none) (fun _ => true) with release := fun _ _ => false }

theorem extraRelease : ∀ j, j < 20 → j + 19 ≠ 25 → (bExtraList xRelease PRelease).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_of rfl rfl _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ (Nat.le_of_ble_eq_true rfl) | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl rfl rfl rfl | exact crashScoped_noCrash rfl
    | exact switchesDeclared_of rfl | exact faithfulB_of rfl | exact joinEnded_of rfl
    | exact lockFifo_of rfl | exact preemptSilent_of_noPreempt (ofList_wellFormed _ _ (simple_noSw rfl)) rfl | exact (hne rfl).elim

theorem indepRelease : (∀ j, j < bLegCount → j ≠ 25 → (bFullList xRelease PRelease).getD j True) ∧
    ¬ (bFullList xRelease PRelease).getD 25 True := by
  refine ⟨bFull_of (fun j hj _ => simple_guarantees rfl _ _ rfl j hj) extraRelease, fun h => ?_⟩
  have h' : xRelease.ReleasesDeclared (fun _ _ => false) fun _ => 1000 := h
  exact Bool.false_ne_true (h'.1 0 0 _ 0 none rfl)

/-- A send on a channel whose protocol allows no message. -/
def evsProtocol : List Ev := [.send 0 ⟨0, 0, 0⟩ 0 false none]

def xProtocol : Execution := Execution.ofList evsProtocol (fun _ => 0)

def PProtocol : BParams := { BParams.neutral (some 0) (fun _ => none) (fun _ => true) with protocol := fun _ => some [] }

theorem extraProtocol : ∀ j, j < 20 → j + 19 ≠ 27 → (bExtraList xProtocol PProtocol).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_of rfl rfl _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ (Nat.le_of_ble_eq_true rfl) | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl rfl rfl rfl | exact crashScoped_noCrash rfl
    | exact switchesDeclared_of rfl | exact faithfulB_of rfl | exact joinEnded_of rfl
    | exact lockFifo_of rfl | exact preemptSilent_of_noPreempt (ofList_wellFormed _ _ (simple_noSw rfl)) rfl | exact (hne rfl).elim

theorem indepProtocol : (∀ j, j < bLegCount → j ≠ 27 → (bFullList xProtocol PProtocol).getD j True) ∧
    ¬ (bFullList xProtocol PProtocol).getD 27 True := by
  refine ⟨bFull_of (fun j hj _ => simple_guarantees rfl _ _ rfl j hj) extraProtocol, fun h => ?_⟩
  have h' : xProtocol.ProtocolsKept (fun _ => some []) := h
  have hw := (h' 0 [] rfl).2 [.send 0 ⟨0, 0, 0⟩ 0 false none] ⟨[0], List.pairwise_singleton _ _, fun i => ⟨fun hi => by
      rw [List.mem_singleton] at hi
      subst hi
      exact ⟨_, rfl, Or.inl ⟨0, ⟨0, 0, 0⟩, false, none, rfl⟩⟩, fun ⟨e, he, _⟩ => by
      have := lt_of_event he
      exact List.mem_singleton.mpr (by change i < 1 at this; omega)⟩, rfl⟩
  cases hw with
  | step hm _ => cases hm

/-- A send on a channel outside the declared reach of its context. -/
def evsReach : List Ev := [.send 0 ⟨0, 0, 0⟩ 0 false none]

def xReach : Execution := Execution.ofList evsReach (fun _ => 0)

def PReach : BParams := { BParams.neutral (some 0) (fun _ => none) (fun _ => true) with reach := fun _ => some ([], []) }

theorem extraReach : ∀ j, j < 20 → j + 19 ≠ 28 → (bExtraList xReach PReach).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_of rfl rfl _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ (Nat.le_of_ble_eq_true rfl) | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl rfl rfl rfl | exact crashScoped_noCrash rfl
    | exact switchesDeclared_of rfl | exact faithfulB_of rfl | exact joinEnded_of rfl
    | exact lockFifo_of rfl | exact preemptSilent_of_noPreempt (ofList_wellFormed _ _ (simple_noSw rfl)) rfl | exact (hne rfl).elim

theorem indepReach : (∀ j, j < bLegCount → j ≠ 28 → (bFullList xReach PReach).getD j True) ∧
    ¬ (bFullList xReach PReach).getD 28 True := by
  refine ⟨bFull_of (fun j hj _ => simple_guarantees rfl _ _ rfl j hj) extraReach, fun h => ?_⟩
  have h' : xReach.ReachKept (fun _ => some ([], [])) (fun _ => false) (fun _ => some (1, 0)) (fun _ => []) := h
  have := (h' 0 _ rfl).2 ([], []) rfl
  cases this

/-- One question asked twice in one start. -/
def evsAsk : List Ev := [.ask 0 5, .ask 0 5]

def xAsk : Execution := Execution.ofList evsAsk (fun _ => 0)

def PAsk : BParams := BParams.neutral (some 0) (fun _ => none) (fun _ => true)

theorem extraAsk : ∀ j, j < 20 → j + 19 ≠ 29 → (bExtraList xAsk PAsk).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_of rfl rfl _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ (Nat.le_of_ble_eq_true rfl) | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl rfl rfl rfl | exact crashScoped_noCrash rfl
    | exact switchesDeclared_of rfl | exact faithfulB_of rfl | exact joinEnded_of rfl
    | exact lockFifo_of rfl | exact preemptSilent_of_noPreempt (ofList_wellFormed _ _ (simple_noSw rfl)) rfl | exact (hne rfl).elim

theorem askCount_one {x : Execution} {c q : Nat}
    (h0 : x.event 0 = some (.ask c q)) (hnc : ¬ x.CrashBetween 0 1) :
    x.askCount 1 c q = 1 := by
  classical
  unfold Execution.askCount
  simp only [List.range_one, List.countP_cons, List.countP_nil, h0, decide_eq_false hnc,
    Bool.not_false, Bool.and_true, Bool.true_and, beq_self_eq_true, eq_self_iff_true, if_true,
    Nat.add_zero]

theorem recvCount_one {x : Execution} {c q : Nat} (h0 : x.event 0 = some (.ask c q)) :
    x.recvCount 1 c q = 0 := by
  unfold Execution.recvCount
  simp only [List.range_one, List.countP_cons, List.countP_nil, h0, reduceCtorEq,
    Bool.false_eq_true, if_false, Nat.add_zero]

theorem indepAsk : (∀ j, j < bLegCount → j ≠ 29 → (bFullList xAsk PAsk).getD j True) ∧
    ¬ (bFullList xAsk PAsk).getD 29 True := by
  refine ⟨bFull_of (fun j hj _ => simple_guarantees rfl _ _ rfl j hj) extraAsk, fun h => ?_⟩
  have h' : AskOnce xAsk := h
  have hnc : ¬ xAsk.CrashBetween 0 1 := by
    rintro ⟨k, hk, _, _⟩
    rcases hk with hk | hk <;> have hm := List.mem_of_getElem? hk
    · simp only [xAsk, Execution.ofList, evsAsk, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h2 | h2 <;> cases h2
    · simp only [xAsk, Execution.ofList, evsAsk, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h2 | h2 <;> cases h2
  have hev0 : xAsk.event 0 = some (.ask 0 5) := rfl
  have h01 := h' 1 0 5 rfl
  rw [askCount_one hev0 hnc, recvCount_one hev0] at h01
  omega

/-- A spawn of context `0`. -/
def evsSpawn : List Ev := [.spawn 1 0 0]

def xSpawn : Execution := Execution.ofList evsSpawn (fun _ => 0)

def PSpawn : BParams := BParams.neutral (some 0) (fun _ => none) (fun _ => true)

theorem extraSpawn : ∀ j, j < 20 → j + 19 ≠ 30 → (bExtraList xSpawn PSpawn).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_of rfl rfl _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ (Nat.le_of_ble_eq_true rfl) | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl rfl rfl rfl | exact crashScoped_noCrash rfl
    | exact switchesDeclared_of rfl | exact faithfulB_of rfl | exact joinEnded_of rfl
    | exact lockFifo_of rfl | exact preemptSilent_of_noPreempt (ofList_wellFormed _ _ (simple_noSw rfl)) rfl | exact (hne rfl).elim

theorem indepSpawn : (∀ j, j < bLegCount → j ≠ 30 → (bFullList xSpawn PSpawn).getD j True) ∧
    ¬ (bFullList xSpawn PSpawn).getD 30 True := by
  refine ⟨bFull_of (fun j hj _ => simple_guarantees rfl _ _ rfl j hj) extraSpawn, fun h => ?_⟩
  have h' : SpawnsConfined xSpawn PSpawn.device := h
  exact h'.1 0 1 0 rfl

/-- A spawn of context `1` into domain `5` from domain `0`, under declarations that allow no domain change. -/
def evsSwitch : List Ev := [.spawn 0 1 5]

def xSwitch : Execution := Execution.ofList evsSwitch (fun _ => 0)

def PSwitch : BParams := { BParams.neutral (some 0) (fun _ => none) (fun _ => true) with switches := fun _ _ => false }

theorem extraSwitch : ∀ j, j < 20 → j + 19 ≠ 34 → (bExtraList xSwitch PSwitch).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_of rfl rfl _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ (Nat.le_of_ble_eq_true rfl) | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl rfl rfl rfl | exact crashScoped_noCrash rfl
    | exact faithfulB_of rfl | exact joinEnded_of rfl
    | exact lockFifo_of rfl | exact preemptSilent_of_noPreempt (ofList_wellFormed _ _ (simple_noSw rfl)) rfl | exact (hne rfl).elim

theorem indepSwitch : (∀ j, j < bLegCount → j ≠ 34 → (bFullList xSwitch PSwitch).getD j True) ∧
    ¬ (bFullList xSwitch PSwitch).getD 34 True := by
  refine ⟨bFull_of (fun j hj _ => simple_guarantees rfl _ _ rfl j hj) extraSwitch, fun h => ?_⟩
  have h' : xSwitch.SwitchesDeclared (fun _ _ => false) := h
  exact absurd (h'.2 0 0 1 5 rfl : (5 : Nat) = 0) (by decide)

end Gabbro.Core.Axiomatic
