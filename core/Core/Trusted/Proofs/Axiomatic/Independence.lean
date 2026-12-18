module

import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepAAsk
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepAConfined
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACurrentB
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACurrent
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepADisjoint
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepALock
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepANoLeak
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepARaceFreeB
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepARaceFree
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepATemporal
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBudgetWF
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBWF
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBErase
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBFlowKey
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBKey
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBTime
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBRequired
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBCrash
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBExclusive
public import Core.Trusted.Proofs.Axiomatic.IndepSpatial
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursConsistent
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursEvery
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursEvery2
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursHolds
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursLive
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursRun
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursWellFormed
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBReadsFrom

/-
  The non-degeneracy of machine B: its 19 guarantees are independent, and every kind of event occurs
  in a consistent run. Each guarantee has its own small run that violates exactly it; the list index
  is the position in `GuaranteeList`.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

theorem guaranteesIndependent : GuaranteesIndependent := by
  intro k hk
  have hk' : k < 19 := hk
  interval_cases k
  · exact wellFormed_independent
  · exact spatial_independent
  · exact temporal_independent
  · exact disjoint_independent
  · exact racefree_independent
  · exact current_independent
  · exact noleak_independent
  · exact confined_independent
  · exact lockdiscipline_independent
  · exact askprovenance_independent
  · exact constTime_independent
  · exact noDownFlow_independent
  · exact cryptoHygiene_independent
  · exact erasure_independent
  · exact budgetsMet_independent
  · exact required_independent
  · exact crashConsistent_independent
  · exact lockExclusive_independent
  · exact readsFrom_independent

/-- Machine B is not degenerate. -/
theorem nonVacuousB : NonVacuousB :=
  ⟨guaranteesIndependent, everyEventOccurs⟩

end Gabbro.Core.Axiomatic
