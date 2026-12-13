module

public import Core.Trusted.Axiomatic.Flow

/-
  Consistency of one run of machine B: the run is well formed and satisfies the 19 core single-run
  guarantees of `GuaranteeList`. The full single-run set of the goal (`CodeModel.BGuarantees` in
  `Goal/Legs2`) adds the remaining legs stated there (limits, clauses, clearance, shares, releases,
  typing, protocols, reach, `AskOnce`, `SpawnsConfined`, `LockRanked`, `ErasesOrdered`, `CrashScoped`,
  `SwitchesDeclared`); `d` is the constant duration, `budget` the domain budgets, `recover` the recovery
  invariant and `outside` the outside parties. Relational guarantees compare sets of runs (`Secrecy`).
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

/-- The single-run guarantees of B in a fixed order; a consistent run satisfies all of them. -/
def GuaranteeList (x : Execution) (d : Option Nat) (budget : Nat → Option Nat) (recover : (Nat → Nat) → Bool)
    (outside : Gabbro.Core.Ref.Ctx → Bool) : List Prop :=
  [x.WellFormed, Spatial x, Temporal x, Disjoint x, RaceFree x, Current x, NoLeak x, Confined x,
   LockDiscipline x, AskProvenance x, ConstTime x d, NoDownFlow x, CryptoHygiene x,
   Erasure x outside, BudgetsMet x budget, Required x, CrashConsistent x recover,
   LockExclusive x, ReadsFromReal x]

/-- The number of single-run guarantees of B. -/
def guaranteeCount : Nat := 19

/-- Independence of the guarantee predicates: for each guarantee some execution breaks it and satisfies all
    others, with the parameters (`d`, budget, recover, outside) chosen freely per witness. This is
    predicate independence over abstract executions, not independence over executions of a code; the goal's
    `NonVacuous` in `Goal.Statement` is the code-realised form: for each non-built-in leg of `BList`, some
    refused program (`¬ M.accepts p`, with `M.rowsHold p h`) has an `execsB` execution that breaks that
    leg, without the satisfies-all-others condition. -/
def GuaranteesIndependent : Prop :=
  ∀ k, k < guaranteeCount → ∃ (x : Execution) (d : Option Nat) (budget : Nat → Option Nat) (recover : (Nat → Nat) →
    Bool)
    (outside : Gabbro.Core.Ref.Ctx → Bool),
    (∀ j, j < guaranteeCount → j ≠ k → (GuaranteeList x d budget recover outside)[j]!) ∧
      ¬ (GuaranteeList x d budget recover outside)[k]!

/-- Every kind of event occurs in some consistent run, with the parameters (`d`, budget, recover, outside)
    chosen freely per event kind. -/
def EveryEventOccurs : Prop :=
  ∀ e : Ev, ∃ (x : Execution) (d : Nat) (budget : Nat → Option Nat) (recover : (Nat → Nat) → Bool)
    (outside : Gabbro.Core.Ref.Ctx → Bool), Consistent x d budget recover outside ∧ ∃ i f, x.event i = some f ∧
      f.ctorIdx = e.ctorIdx

/-- B's guarantee predicates are not degenerate: they are independent over abstract executions, and every
    kind of event occurs in a consistent run, the parameters chosen freely per witness in both. -/
def NonVacuousB : Prop :=
  GuaranteesIndependent ∧ EveryEventOccurs

end Gabbro.Core.Axiomatic
