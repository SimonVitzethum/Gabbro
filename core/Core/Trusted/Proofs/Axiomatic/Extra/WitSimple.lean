module

public import Core.Trusted.Proofs.Axiomatic.Extra.Assemble
import Mathlib.Tactic.IntervalCases

/-
  Six legs of B beyond the twenty guarantees, each broken by an execution of simple events that keeps every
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

theorem extraClause : ∀ j, j < 16 → j + 20 ≠ 22 → (bExtraList xClause PClause).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_none _ _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl | exact crashScoped_noCrash rfl
    | exact switchesDeclared_of rfl | exact (hne rfl).elim

theorem indepClause : (∀ j, j < bLegCount → j ≠ 22 → (bFullList xClause PClause).getD j True) ∧
    ¬ (bFullList xClause PClause).getD 22 True := by
  refine ⟨bFull_of (fun j hj _ => simple_guarantees rfl _ _ rfl j hj) extraClause, fun h => ?_⟩
  have h' : ClausesKept xClause := h
  exact Bool.false_ne_true (h' 0 0 false rfl)

/-- A release on a channel its context may not release on. -/
def evsRelease : List Ev := [.send 0 ⟨0, 0, 0⟩ 0 true none]

def xRelease : Execution := Execution.ofList evsRelease (fun _ => 0)

def PRelease : BParams := { BParams.neutral (some 0) (fun _ => none) (fun _ => true) with release := fun _ _ => false }

theorem extraRelease : ∀ j, j < 16 → j + 20 ≠ 26 → (bExtraList xRelease PRelease).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_none _ _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl | exact crashScoped_noCrash rfl
    | exact switchesDeclared_of rfl | exact (hne rfl).elim

theorem indepRelease : (∀ j, j < bLegCount → j ≠ 26 → (bFullList xRelease PRelease).getD j True) ∧
    ¬ (bFullList xRelease PRelease).getD 26 True := by
  refine ⟨bFull_of (fun j hj _ => simple_guarantees rfl _ _ rfl j hj) extraRelease, fun h => ?_⟩
  have h' : xRelease.ReleasesDeclared (fun _ _ => false) := h
  exact Bool.false_ne_true (h' 0 0 _ 0 none rfl)

/-- A send on a channel whose protocol allows no message. -/
def evsProtocol : List Ev := [.send 0 ⟨0, 0, 0⟩ 0 false none]

def xProtocol : Execution := Execution.ofList evsProtocol (fun _ => 0)

def PProtocol : BParams := { BParams.neutral (some 0) (fun _ => none) (fun _ => true) with protocol := fun _ => some [] }

theorem extraProtocol : ∀ j, j < 16 → j + 20 ≠ 28 → (bExtraList xProtocol PProtocol).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_none _ _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl | exact crashScoped_noCrash rfl
    | exact switchesDeclared_of rfl | exact (hne rfl).elim

theorem indepProtocol : (∀ j, j < bLegCount → j ≠ 28 → (bFullList xProtocol PProtocol).getD j True) ∧
    ¬ (bFullList xProtocol PProtocol).getD 28 True := by
  refine ⟨bFull_of (fun j hj _ => simple_guarantees rfl _ _ rfl j hj) extraProtocol, fun h => ?_⟩
  have h' : xProtocol.ProtocolsKept (fun _ => some []) := h
  have hw := (h' 0 [] rfl).2 [.send 0 ⟨0, 0, 0⟩ 0 false none] ⟨[0], List.pairwise_singleton _ _, fun i => ⟨fun hi => by
      rw [List.mem_singleton] at hi
      subst hi
      exact ⟨_, rfl, Or.inl ⟨0, ⟨0, 0, 0⟩, false, none, rfl⟩⟩, fun ⟨e, he, _⟩ => by
      have := lt_of_event he
      exact List.mem_singleton.mpr (by change i < 1 at this; omega)⟩, rfl⟩
  cases hw

/-- A send on a channel outside the declared reach of its context. -/
def evsReach : List Ev := [.send 0 ⟨0, 0, 0⟩ 0 false none]

def xReach : Execution := Execution.ofList evsReach (fun _ => 0)

def PReach : BParams := { BParams.neutral (some 0) (fun _ => none) (fun _ => true) with reach := fun _ => some ([], []) }

theorem extraReach : ∀ j, j < 16 → j + 20 ≠ 29 → (bExtraList xReach PReach).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_none _ _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl | exact crashScoped_noCrash rfl
    | exact switchesDeclared_of rfl | exact (hne rfl).elim

theorem indepReach : (∀ j, j < bLegCount → j ≠ 29 → (bFullList xReach PReach).getD j True) ∧
    ¬ (bFullList xReach PReach).getD 29 True := by
  refine ⟨bFull_of (fun j hj _ => simple_guarantees rfl _ _ rfl j hj) extraReach, fun h => ?_⟩
  have h' : xReach.ReachKept (fun _ => some ([], [])) (fun _ => false) := h
  have := h' 0 _ rfl ([], []) rfl
  cases this

/-- One question asked twice in one start. -/
def evsAsk : List Ev := [.ask 0 5, .ask 0 5]

def xAsk : Execution := Execution.ofList evsAsk (fun _ => 0)

def PAsk : BParams := BParams.neutral (some 0) (fun _ => none) (fun _ => true)

theorem extraAsk : ∀ j, j < 16 → j + 20 ≠ 30 → (bExtraList xAsk PAsk).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_none _ _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl | exact crashScoped_noCrash rfl
    | exact switchesDeclared_of rfl | exact (hne rfl).elim

theorem indepAsk : (∀ j, j < bLegCount → j ≠ 30 → (bFullList xAsk PAsk).getD j True) ∧
    ¬ (bFullList xAsk PAsk).getD 30 True := by
  refine ⟨bFull_of (fun j hj _ => simple_guarantees rfl _ _ rfl j hj) extraAsk, fun h => ?_⟩
  have h' : AskOnce xAsk := h
  rcases h' 0 1 0 0 5 rfl rfl (by decide) with ⟨k, hk, _⟩ | ⟨k, hk, _⟩ <;>
    (have := List.all_eq_true.mp (show noCrash evsAsk = true from rfl) _ (mem_of_event hk); cases this)

/-- A spawn of context `0`. -/
def evsSpawn : List Ev := [.spawn 1 0 0]

def xSpawn : Execution := Execution.ofList evsSpawn (fun _ => 0)

def PSpawn : BParams := BParams.neutral (some 0) (fun _ => none) (fun _ => true)

theorem extraSpawn : ∀ j, j < 16 → j + 20 ≠ 31 → (bExtraList xSpawn PSpawn).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_none _ _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl | exact crashScoped_noCrash rfl
    | exact switchesDeclared_of rfl | exact (hne rfl).elim

theorem indepSpawn : (∀ j, j < bLegCount → j ≠ 31 → (bFullList xSpawn PSpawn).getD j True) ∧
    ¬ (bFullList xSpawn PSpawn).getD 31 True := by
  refine ⟨bFull_of (fun j hj _ => simple_guarantees rfl _ _ rfl j hj) extraSpawn, fun h => ?_⟩
  have h' : SpawnOnce xSpawn := h
  exact h'.1 0 1 0 rfl

/-- A spawn of context `1` into domain `5` from domain `0`, under declarations that allow no domain change. -/
def evsSwitch : List Ev := [.spawn 0 1 5]

def xSwitch : Execution := Execution.ofList evsSwitch (fun _ => 0)

def PSwitch : BParams := { BParams.neutral (some 0) (fun _ => none) (fun _ => true) with switches := fun _ _ => false }

theorem extraSwitch : ∀ j, j < 16 → j + 20 ≠ 35 → (bExtraList xSwitch PSwitch).getD j True := by
  intro j hj hne
  interval_cases j <;> first
    | exact memoryWithin_none _ | exact storesWithinLabel_of rfl | exact clausesKept_of rfl
    | exact outsideCleared_none _ _ | exact sharesConfined_of rfl | exact holdWithin_none _
    | exact releasesDeclared_all _ | exact typed_of rfl | exact protocolsKept_none _
    | exact reachKept_none _ _ | exact askOnce_of rfl | exact spawnOnce_of rfl rfl
    | exact lockRanked_of rfl | exact erasesOrdered_of rfl | exact crashScoped_noCrash rfl
    | exact (hne rfl).elim

theorem indepSwitch : (∀ j, j < bLegCount → j ≠ 35 → (bFullList xSwitch PSwitch).getD j True) ∧
    ¬ (bFullList xSwitch PSwitch).getD 35 True := by
  refine ⟨bFull_of (fun j hj _ => simple_guarantees rfl _ _ rfl j hj) extraSwitch, fun h => ?_⟩
  have h' : xSwitch.SwitchesDeclared (fun _ _ => false) := h
  have hd : xSwitch.DomainAt 0 0 0 :=
    Or.inr ⟨fun s d' hpo _ => absurd hpo.1 (Nat.not_lt_zero s),
      Or.inr ⟨fun s c0 d' _ hb => absurd (ofList_hb_lt (simple_noSw (evs := evsSwitch) rfl) s 0 hb)
        (Nat.not_lt_zero s), rfl⟩⟩
  exact Bool.false_ne_true ((h'.2 0 0 1 5 rfl).1 0 hd)

end Gabbro.Core.Axiomatic
