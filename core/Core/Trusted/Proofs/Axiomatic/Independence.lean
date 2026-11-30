module

import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepAAsk
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepAConfined
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACurrentB
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACurrent
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepADevice
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepADisjoint
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepALock
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepANoLeak
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepARaceFreeB
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepARaceFree
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepARightsShrink
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepATemporal
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBActive
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBarrier
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBudgetWF
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBCrash
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBEraseTakeBack
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBFlowKey
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBJump
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBKey
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBTakeBack
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBTime
public import Core.Trusted.Proofs.Axiomatic.IndepSpatial
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursConsistent
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursEvery
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursHolds
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursLive
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursRun
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursWellFormed

/-
  The non-degeneracy of machine B: its 22 guarantees are independent, and every kind of event occurs
  in a consistent run. Each guarantee has its own small run that violates exactly it; the list index
  is the position in `GuaranteeList`.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

theorem guaranteesIndependent : GuaranteesIndependent := by
  intro k hk
  have hk' : k < 22 := hk
  interval_cases k
  · exact wellFormed_independent
  · exact spatial_independent
  · exact temporal_independent
  · exact disjoint_independent
  · exact racefree_independent
  · exact current_independent
  · exact noleak_independent
  · exact confined_independent
  · exact rightsshrink_independent
  · exact lockdiscipline_independent
  · exact askprovenance_independent
  · exact devicephase_independent
  · exact activeOnly_independent
  · exact crashConsistent_independent
  · exact constTime_independent
  · exact barrierComplete_independent
  · exact jumpDeclared_independent
  · exact noDownFlow_independent
  · exact cryptoHygiene_independent
  · exact erasure_independent
  · exact takeBackOrder_independent
  · exact budgetsMet_independent

/-- Machine B is not degenerate. -/
theorem nonVacuousB : NonVacuousB :=
  ⟨guaranteesIndependent, everyEventOccurs⟩

end Gabbro.Core.Axiomatic
