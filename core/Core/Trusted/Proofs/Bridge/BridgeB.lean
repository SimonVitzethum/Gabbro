module

public import Core.Trusted.Proofs.Bridge.Base.WellFormed3
public import Core.Trusted.Proofs.Bridge.Control.Active2
public import Core.Trusted.Proofs.Bridge.Control.Budget
public import Core.Trusted.Proofs.Bridge.Control.Control1
public import Core.Trusted.Proofs.Bridge.Control.Local
public import Core.Trusted.Proofs.Bridge.Control.Locks4
public import Core.Trusted.Proofs.Bridge.Memory.Access2
public import Core.Trusted.Proofs.Bridge.Memory.Crypto3
public import Core.Trusted.Proofs.Bridge.Memory.Hold.Hold17
public import Core.Trusted.Proofs.Bridge.Memory.TakeBack

/-
  Bridge B: every finite run of an accepted program, read as events, is a consistent execution of
  machine B with the program's declared comparison duration and budgets.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Accepted)

/-- Bridge B holds: each of the 22 parts of `Consistent` holds in the reading of the admitted reference
    run that every run of an accepted program emits. -/
theorem bridgeB : BridgeB := by
  intro p hp es u h
  have hr := admRun_of_accepted hp h
  exact ⟨wellFormed_readB hr, spatial_readB hr, temporal_readB hr, disjoint_readB hr, raceFree_readB hr,
    current_readB hr, noLeak_readB hr, confined_readB hr, rightsShrink_readB hr, lockDiscipline_readB hr,
    askProvenance_readB hr, devicePhase_readB hr, activeOnly_readB hr, crashConsistent_readB hr,
    constTime_readB hr, barrierComplete_readB hr, jumpDeclared_readB hr, noDownFlow_readB hr,
    cryptoHygiene_readB hr, erasure_readB hr, takeBackOrder_readB hr, budgetsMet_readB hr⟩

end Gabbro.Core.Bridge
