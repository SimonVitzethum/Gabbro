module

public import Core.Trusted.Reach
public import Core.Trusted.Properties2

/-
  The named guarantees of a whole run of the reference machine (`RunGuarantees`), which the goal states of
  every run of machine A of every accepted program. Race freedom in A orders the steps of a run by every
  synchronisation B knows (`StepHb`).
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The guarantees of a run, as the named properties of `Properties` and `Properties2`. -/
structure RunGuarantees (decl : Decl) (init : State) (run : Run) : Prop where
  memorySafe : MemorySafe init run
  toctouFree : ToctouFree init run
  leakFree : LeakFree init run
  noDownFlow : NoDownFlow init run
  cryptoHygienic : CryptoHygienic init run
  erasure : Erasure decl.outside init run
  confinement : Confinement init run
  lockDiscipline : LockDiscipline init run
  askProvenance : AskProvenance init run
  constTime : ConstTime decl.constDuration init run
  rightsOnlyShrink : RightsOnlyShrink init run
  raceFree : RaceFree init run
  budgetsMet : BudgetsMet decl.budget init run
  required : Required init run
  crashConsistent : CrashConsistent decl init run
  clausesHold : ClausesHold init run
  boundsMet : BoundsMet decl init run
  faithful : Faithful init run
  outsideCleared : OutsideCleared decl init run

end Gabbro.Core.Ref
