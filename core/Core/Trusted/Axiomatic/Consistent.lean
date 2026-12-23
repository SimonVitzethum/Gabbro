module

public import Core.Trusted.Axiomatic.Flow

/-
  Consistency of one run of machine B: the run is well formed and satisfies the 19 core single-run
  guarantees of `GuaranteeList`. The full single-run set of the goal (`CodeModel.BGuarantees` in
  `Goal/Legs2`) adds the remaining legs stated there (limits, clauses, clearance, shares, releases,
  typing, protocols, reach, `AskOnce`, `SpawnsConfined`, `LockRanked`, `ErasesOrdered`, `CrashScoped`,
  `SwitchesDeclared`); `chan` gives the channel levels, `d` the constant duration, `budget` the domain budgets,
  `recover` the recovery invariant and `outside` the outside parties. Relational ones compare sets of runs (`Secrecy`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

/-- A consistent run: well formed and satisfying all single-run guarantees. -/
structure Consistent (x : Execution) (chan : Nat → Nat) (d : Option Nat) (budget : Nat → Option Nat)
    (recover : (Nat → Nat) → Bool) (outside : Gabbro.Core.Ref.Ctx → Bool) (atomic : Bool) : Prop where
  wellFormed : x.WellFormed
  spatial : Spatial x
  temporal : Temporal x
  disjoint : Disjoint x
  raceFree : RaceFree x
  current : Current x
  noLeak : NoLeak x
  confined : Confined x
  lockDiscipline : LockDiscipline x
  askProvenance : AskProvenance x
  constTime : ConstTime x d
  noDownFlow : NoDownFlow x chan
  cryptoHygiene : CryptoHygiene x
  erasure : Erasure x outside
  budgetsMet : BudgetsMet x budget
  required : Required x
  crashConsistent : CrashConsistent x recover atomic
  lockExclusive : LockExclusive x
  readsFrom : ReadsFromReal x

/-- The single-run guarantees of B in a fixed order; a consistent run satisfies all of them. -/
def GuaranteeList (x : Execution) (chan : Nat → Nat) (d : Option Nat) (budget : Nat → Option Nat)
    (recover : (Nat → Nat) → Bool) (outside : Gabbro.Core.Ref.Ctx → Bool) (atomic : Bool) : List Prop :=
  [x.WellFormed, Spatial x, Temporal x, Disjoint x, RaceFree x, Current x, NoLeak x, Confined x,
   LockDiscipline x, AskProvenance x, ConstTime x d, NoDownFlow x chan, CryptoHygiene x,
   Erasure x outside, BudgetsMet x budget, Required x, CrashConsistent x recover atomic,
   LockExclusive x, ReadsFromReal x]

/- Independence of the guarantee predicates over abstract executions and the occurrence of every
    event kind in a consistent run are proved in `Proofs` (the `nonVacuousB` theorem there); no leg of
    the goal over Tier 1 uses them, so they are not part of the trusted base. -/

end Gabbro.Core.Axiomatic
