module

public import Core.Trusted.Proofs.Axiomatic.Extra.Old
public import Core.Trusted.Proofs.Axiomatic.Extra.WitSimple
public import Core.Trusted.Proofs.Axiomatic.Extra.WitCell
public import Core.Trusted.Proofs.Axiomatic.Extra.Pass
public import Core.Trusted.Proofs.Axiomatic.Extra.Erase
public import Core.Trusted.Proofs.Axiomatic.Extra.New.WitJoin
public import Core.Trusted.Proofs.Axiomatic.Extra.New.WitPreempt
public import Core.Trusted.Proofs.Axiomatic.Extra.New.WitRead
public import Core.Trusted.Proofs.Axiomatic.Extra.New.BuiltIn
public import Core.Trusted.Proofs.Axiomatic.Extra.New.WitRf
import Mathlib.Tactic.IntervalCases

/-
  The legs of B are independent: for each of the thirty-five legs the goal lists over B, an execution breaks it
  and keeps every other. The nineteen guarantees are broken by the executions of `guaranteesIndependent`, which
  keep every leg beyond them under the neutral declarations; the sixteen further legs by their own executions.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- An execution that breaks one of the nineteen guarantees and keeps the others, and keeps every further leg
    under the neutral declarations, breaks that leg among all and keeps every other. -/
theorem indep_of_core {x : Execution} {d : Option Nat} {b : Nat → Option Nat} {r : (Nat → Nat) → Bool} {k : Nat}
    (hk : k < 19)
    (hc : (∀ j, j < guaranteeCount → j ≠ k → (GuaranteeList x d b r (fun _ => false) true)[j]!) ∧
      ¬ (GuaranteeList x d b r (fun _ => false) true)[k]!)
    (he : ∀ j, j < 16 → (bExtraList x (BParams.neutral d b r)).getD j True) :
    (∀ j, j < bLegCount → j ≠ k → (bFullList x (BParams.neutral d b r)).getD j True) ∧
      ¬ (bFullList x (BParams.neutral d b r)).getD k True := by
  refine ⟨bFull_of hc.1 (fun j hj _ => he j hj), fun h => ?_⟩
  interval_cases k <;> exact hc.2 h

/-- The thirty-five legs of B are independent. -/
theorem bLegsIndependent : BLegsIndependent := by
  intro k hk
  have hk' : k < 35 := hk
  interval_cases k
  · exact ⟨xWfBad, BParams.neutral (some 0) (fun _ => some 0) (fun _ => true), indep_of_core (by omega) wellFormed_independent_core extra_xWfBad⟩
  · exact ⟨xSpatial, BParams.neutral (some 0) (fun _ => some 8) (fun _ => true), indep_of_core (by omega) spatial_independent_core extra_xSpatial⟩
  · exact ⟨runTemporal, BParams.neutral (some 0) (fun _ => none) (fun _ => true), indep_of_core (by omega) temporal_independent_core extra_runTemporal⟩
  · exact ⟨runDisjoint, BParams.neutral (some 0) (fun _ => none) (fun _ => true), indep_of_core (by omega) disjoint_independent_core extra_runDisjoint⟩
  · exact ⟨runRaceFree, BParams.neutral (some 0) (fun _ => none) (fun _ => true), indep_of_core (by omega) racefree_independent_core extra_runRaceFree⟩
  · exact ⟨runCurrent, BParams.neutral (some 0) (fun _ => none) (fun _ => true), indep_of_core (by omega) current_independent_core extra_runCurrent⟩
  · exact ⟨runNoLeak, BParams.neutral (some 0) (fun _ => none) (fun _ => true), indep_of_core (by omega) noleak_independent_core extra_runNoLeak⟩
  · exact ⟨runConfined, BParams.neutral (some 0) (fun _ => none) (fun _ => true), indep_of_core (by omega) confined_independent_core extra_runConfined⟩
  · exact ⟨runLockDiscipline, BParams.neutral (some 0) (fun _ => none) (fun _ => true), indep_of_core (by omega) lockdiscipline_independent_core extra_runLockDiscipline⟩
  · exact ⟨runAskProvenance, BParams.neutral (some 0) (fun _ => none) (fun _ => true), indep_of_core (by omega) askprovenance_independent_core extra_runAskProvenance⟩
  · exact ⟨xTime, BParams.neutral (some 0) (fun _ => some 8) (fun _ => true), indep_of_core (by omega) constTime_independent_core extra_xTime⟩
  · exact ⟨xFlow, BParams.neutral (some 0) (fun _ => some 0) (fun _ => true), indep_of_core (by omega) noDownFlow_independent_core extra_xFlow⟩
  · exact ⟨xKey, BParams.neutral (some 0) (fun _ => some 0) (fun _ => true), indep_of_core (by omega) cryptoHygiene_independent_core extra_xKey⟩
  · exact ⟨xErase, BParams.neutral (some 0) (fun _ => some 8) (fun _ => true), indep_of_core (by omega) erasure_independent_core extra_xErase⟩
  · exact ⟨xBudget, BParams.neutral (some 0) (fun _ => some 0) (fun _ => true), indep_of_core (by omega) budgetsMet_independent_core extra_xBudget⟩
  · exact ⟨xReq, BParams.neutral (some 0) (fun _ => some 8) (fun _ => true), indep_of_core (by omega) required_independent_core extra_xReq⟩
  · exact ⟨occursX, BParams.neutral (some 0) (fun _ => none) (fun _ => false), indep_of_core (by omega) crashConsistent_independent_core extra_occursX⟩
  · exact ⟨xEx, BParams.neutral (some 0) (fun _ => some 8) (fun _ => true), indep_of_core (by omega) lockExclusive_independent_core extra_xEx⟩
  · exact ⟨xRf, BParams.neutral (some 0) (fun _ => some 0) (fun _ => true), indep_of_core (by omega) readsFrom_independent_core extra_xRf⟩
  · exact ⟨xCell 0 0 (fun _ => some (0, 1)), PMem, indepMem⟩
  · exact ⟨xCell 0 1 (fun _ => some (0, 1)), PLabel, indepLabel⟩
  · exact ⟨xClause, PClause, indepClause⟩
  · exact ⟨xGr, PGrant, indepGrant⟩
  · exact ⟨xShB, PShareBad, indepShareBad⟩
  · exact ⟨xHoldLong, PHold, indepHold⟩
  · exact ⟨xRelease, PRelease, indepRelease⟩
  · exact ⟨xCell 0 0 (fun _ => none), PTyped, indepTyped⟩
  · exact ⟨xProtocol, PProtocol, indepProtocol⟩
  · exact ⟨xReach, PReach, indepReach⟩
  · exact ⟨xAsk, PAsk, indepAsk⟩
  · exact ⟨xSpawn, PSpawn, indepSpawn⟩
  · exact ⟨xRank, PRank, indepRank⟩
  · exact ⟨xEr, PEr, indepEr⟩
  · exact ⟨xCr, PCr, indepCr⟩
  · exact ⟨xSwitch, PSwitch, indepSwitch⟩

end Gabbro.Core.Axiomatic
