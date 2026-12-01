module

public import Core.Trusted.Simulation
public import Core.Trusted.Properties2

/-
  The single interface through which the whole of `Core` is judged. The model contains no runnable
  code: it is a model of the language. Unsafe behavior in the model machine is only a stopping error
  step, so every step of every program carries all per-step guarantees; acceptance rules out error
  steps and steps that get stuck before the run is final. `Realization` is the bridge from such a model
  machine to the reference machine `Ref`: its steps follow `Ref` and every program, accepted or not,
  satisfies the guarantees on the reference run its own events emit. `Realization.Correct` adds
  non-degeneracy. Whatever else `Core` defines matters for correctness only as far as the kernel needs
  it to construct a realization. This file holds definitions and statements only; their proofs live in
  `Trusted/Proofs/Ref/RealizationProofs`.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- All per-step guarantees of the reference machine at once; `d` is the declared constant duration and
    `budget` the declared budget of each domain. -/
def stepGuarantees (d : Nat) (budget : Domain → Option Nat) (s : State) (r : Step) : Prop :=
  memorySafeAt s r ∧ toctouFreeAt s r ∧ leakFreeAt s r ∧ noDownFlowAt s r ∧ cryptoHygienicAt s r ∧
  erasureAt s r ∧ confinementAt s r ∧ lockDisciplineAt s r ∧ askProvenanceAt s r ∧ devicePhaseAt s r ∧
  activeOnlyAt s r ∧ crashConsistentAt s r ∧ ctEqDurAt d s r ∧ barrierCompleteAt s r ∧
  rightsOnlyShrinkAt s r ∧ jumpDeclaredAt s r ∧ takeBackOrderAt s r ∧ raceStepProp s r ∧
  budgetStepProp budget s r

/-- The guarantees of a run, as the named properties of `Properties` and `Properties2`. -/
structure RunGuarantees (d : Nat) (budget : Domain → Option Nat) (init : State) (run : Run) : Prop where
  memorySafe : MemorySafe init run
  toctouFree : ToctouFree init run
  leakFree : LeakFree init run
  noDownFlow : NoDownFlow init run
  cryptoHygienic : CryptoHygienic init run
  erasure : Erasure init run
  confinement : Confinement init run
  lockDiscipline : LockDiscipline init run
  askProvenance : AskProvenance init run
  devicePhase : DevicePhase init run
  activeOnly : ActiveOnly init run
  crashConsistent : CrashConsistent init run
  constTime : ConstTime d init run
  barrierComplete : BarrierComplete init run
  rightsOnlyShrink : RightsOnlyShrink init run
  jumpDeclared : JumpDeclared init run
  erasureOrder : ErasureOrder init run
  raceFree : RaceFree init run
  budgetsMet : BudgetsMet budget init run

/-- A model machine bridged to `Ref`: every step follows its emitted reference step or is invisible,
    every step of every program carries the guarantees, a program starts without a race and within its
    budgets, and an accepted program never makes an error step and is never stuck before its run is
    final (a final state makes no step). `accepts` is a proposition, not a Boolean checker:
    decidability of acceptance is a theorem. -/
structure Realization where
  Program : Type
  Sys : Type
  Ev : Type
  init : Program → Sys
  step : Program → Sys → Option Ev → Sys → Prop
  emit : Option Ev → Option Step
  abs : Sys → State
  isError : Ev → Prop
  final : Sys → Prop
  accepts : Program → Prop
  constDuration : Program → Nat
  budget : Program → Domain → Option Nat
  simulates : ∀ p, Simulates (step p) emit abs
  stepsGuaranteed : ∀ p, VisibleSteps (step p) emit abs (stepGuarantees (constDuration p) (budget p))
  startClean : ∀ p, (∀ i j, ¬ Race (abs (init p)).events i j) ∧
    ∀ d b, budget p d = some b → (abs (init p)).elapsed d ≤ b
  finalStops : ∀ p s e t, final s → ¬ step p s e t
  progress : ∀ p, accepts p → ∀ s, Reaches (step p) (init p) s →
    (∀ e t, step p s e t → ∀ ev, e = some ev → ¬ isError ev) ∧ (¬ final s → ∃ e t, step p s e t)

/-- A degenerate realization cannot satisfy this: accepted and rejected programs exist, and every
    constructor of `Ref.Step` is emitted at a reachable step of some accepted program. -/
def Realization.NonVacuous (R : Realization) : Prop :=
  (∃ p, R.accepts p) ∧ (∃ p, ¬ R.accepts p) ∧
  ∀ r : Step, ∃ p, R.accepts p ∧ ∃ s e t r', Reaches (R.step p) (R.init p) s ∧ R.step p s e t ∧
    R.emit e = some r' ∧ r'.ctorIdx = r.ctorIdx

/-- The single claim of the whole model: the realization is non-degenerate and, for every finite run
    of every program, the reference run emitted by exactly that run's events reaches its projection
    and satisfies all guarantees. -/
def Realization.Correct (R : Realization) : Prop :=
  R.NonVacuous ∧ ∀ p, ∀ {es u}, ReachesBy (R.step p) (R.init p) es u →
    R.abs u = State.after (R.abs (R.init p)) (emitted R.emit es) ∧
      RunGuarantees (R.constDuration p) (R.budget p) (R.abs (R.init p)) (emitted R.emit es)

end Gabbro.Core.Ref
