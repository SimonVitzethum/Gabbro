module

public import Core.Trusted.Axiomatic.Relational

/-
  Consistency of one run of machine B: the run is well formed and satisfies every guarantee that is a
  property of a single event graph. `d` is the declared constant duration of comparisons, `budget` the
  budget of each domain and `recover` the declared recovery invariant and `outside`
  the outside parties. The relational guarantees are stated for sets of runs in `Relational`.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

/-- A consistent run: well formed and satisfying all single-run guarantees. -/
structure Consistent (x : Execution) (d : Option Nat) (budget : Nat → Option Nat) (recover : (Nat → Nat) → Bool)
    (outside : Gabbro.Core.Ref.Ctx → Bool) : Prop where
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
  constTime : ConstTime x d
  noDownFlow : NoDownFlow x
  cryptoHygiene : CryptoHygiene x
  erasure : Erasure x outside
  budgetsMet : BudgetsMet x budget
  required : Required x
  crashConsistent : CrashConsistent x recover
  lockExclusive : LockExclusive x
  readsFrom : ReadsFromReal x

end Gabbro.Core.Axiomatic
