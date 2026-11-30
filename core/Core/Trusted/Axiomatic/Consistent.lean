module

public import Core.Trusted.Axiomatic.Relational

/-
  Consistency of one run of machine B: the run is well formed and satisfies every guarantee that is a
  property of a single event graph. `d` is the declared constant duration of comparisons and `budget` the
  budget of each domain. The relational guarantees are stated for sets of runs in `Relational`.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

/-- A consistent run: well formed and satisfying all single-run guarantees. -/
structure Consistent (x : Execution) (d : Nat) (budget : Nat → Option Nat) : Prop where
  wellFormed : x.WellFormed
  spatial : Spatial x
  temporal : Temporal x
  disjoint : Disjoint x
  raceFree : RaceFree x
  current : Current x
  noLeak : NoLeak x
  confined : Confined x
  rightsShrink : RightsShrink x
  lockDiscipline : LockDiscipline x
  askProvenance : AskProvenance x
  devicePhase : DevicePhase x
  activeOnly : ActiveOnly x
  crashConsistent : CrashConsistent x
  constTime : ConstTime x d
  barrierComplete : BarrierComplete x
  jumpDeclared : JumpDeclared x
  noDownFlow : NoDownFlow x
  cryptoHygiene : CryptoHygiene x
  erasure : Erasure x
  takeBackOrder : TakeBackOrder x
  budgetsMet : BudgetsMet x budget

end Gabbro.Core.Axiomatic
