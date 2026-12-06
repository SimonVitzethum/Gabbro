module

public import Core.Trusted.Axiomatic.Consistent

/-
  Machine B is not degenerate. Every guarantee is needed: some run breaks exactly that guarantee and
  satisfies all the others. And the guarantees are not empty: every kind of event occurs in some
  consistent run. A guarantee that nothing can violate, or a run that nothing can satisfy, would make
  the axioms decoration.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

/-- The single-run guarantees of B in a fixed order; a consistent run satisfies all of them. -/
def GuaranteeList (x : Execution) (d : Option Nat) (budget : Nat → Option Nat) (recover : (Nat → Nat) → Bool)
    (outside : Gabbro.Core.Ref.Ctx → Bool) : List Prop :=
  [x.WellFormed, Spatial x, Temporal x, Disjoint x, RaceFree x, Current x, NoLeak x, Confined x,
   RightsShrink x, LockDiscipline x, AskProvenance x, ConstTime x d, NoDownFlow x, CryptoHygiene x,
   Erasure x outside, BudgetsMet x budget, Required x, CrashConsistent x recover,
   LockExclusive x, ReadsFromReal x]

/-- The number of single-run guarantees of B. -/
def guaranteeCount : Nat := 20

/-- Independence of the guarantees: for each guarantee some run breaks it and satisfies all others. -/
def GuaranteesIndependent : Prop :=
  ∀ k, k < guaranteeCount → ∃ (x : Execution) (d : Option Nat) (budget : Nat → Option Nat) (recover : (Nat → Nat) → Bool)
    (outside : Gabbro.Core.Ref.Ctx → Bool),
    (∀ j, j < guaranteeCount → j ≠ k → (GuaranteeList x d budget recover outside)[j]!) ∧
      ¬ (GuaranteeList x d budget recover outside)[k]!

/-- Every kind of event occurs in some consistent run. -/
def EveryEventOccurs : Prop :=
  ∀ e : Ev, ∃ (x : Execution) (d : Nat) (budget : Nat → Option Nat) (recover : (Nat → Nat) → Bool)
    (outside : Gabbro.Core.Ref.Ctx → Bool), Consistent x d budget recover outside ∧ ∃ i f, x.event i = some f ∧ f.ctorIdx = e.ctorIdx

/-- B is not degenerate: its guarantees are independent and every kind of event occurs in a consistent run. -/
def NonVacuousB : Prop :=
  GuaranteesIndependent ∧ EveryEventOccurs

end Gabbro.Core.Axiomatic
