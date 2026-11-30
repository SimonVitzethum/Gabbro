module

public import Core.Trusted.Simulation
public import Core.Trusted.Properties2

/-
  The single interface through which the whole of `Core` is judged. A realization names a program type,
  a system that runs programs, the projection of system states onto `Ref.State`, the checker's verdict
  and nothing else. The statement `Realization.guarantees` says: for an accepted program, every
  finite run of the system follows a reference run that satisfies every per-step guarantee of
  `Properties` and `Properties2`. Whatever else `Core` defines (the base calculus, the denotation, the
  clause calculus, the group rules, the linker, the memory models, every pinned statement) matters for
  correctness only as far as the kernel needs it to construct a `Realization`; it carries no claim of
  its own. `Realization.NonVacuous` states what a degenerate instance cannot satisfy: accepted and
  rejected programs exist, and for every constructor of `Ref.Step` an accepted program reaches a step
  that the system emits as that constructor.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- All per-step guarantees of the reference machine at once; `d` is the declared constant duration. -/
def stepGuarantees (d : Nat) (s : State) (r : Step) : Prop :=
  memorySafeAt s r ∧ toctouFreeAt s r ∧ leakFreeAt s r ∧ noDownFlowAt s r ∧ cryptoHygienicAt s r ∧
  erasureAt s r ∧ confinementAt s r ∧ lockDisciplineAt s r ∧ askProvenanceAt s r ∧ devicePhaseAt s r ∧
  activeOnlyAt s r ∧ crashConsistentAt s r ∧ ctEqDurAt d s r ∧ barrierCompleteAt s r ∧
  rightsOnlyShrinkAt s r ∧ jumpDeclaredAt s r ∧ takeBackOrderAt s r

/-- The guarantees of a run, as the named properties of `Properties` and `Properties2`. -/
structure RunGuarantees (d : Nat) (init : State) (run : Run) : Prop where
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

/-- A realization of the language on top of the reference machine. -/
structure Realization where
  Program : Type
  Sys : Type
  Ev : Type
  init : Program → Sys
  step : Program → Sys → Option Ev → Sys → Prop
  emit : Option Ev → Option Step
  abs : Sys → State
  accepts : Program → Prop
  constDuration : Nat
  simulates : ∀ p, Simulates (step p) emit abs
  stepsGuaranteed : ∀ p, accepts p →
    VisibleSteps (step p) emit abs (stepGuarantees constDuration)

/-- The guarantees of an accepted program follow from the simulation alone. -/
theorem Realization.guarantees (R : Realization) (p : R.Program) (hp : R.accepts p) {u : R.Sys}
    (hrun : Reaches (R.step p) (R.init p) u) :
    ∃ run : Run, R.abs u = State.after (R.abs (R.init p)) run ∧
      RunGuarantees R.constDuration (R.abs (R.init p)) run := by
  rcases simulates_allSteps (R.simulates p) (R.stepsGuaranteed p hp) hrun with ⟨run, hfinal, hall⟩
  refine ⟨run, hfinal, ?_⟩
  have pick : ∀ (Q : State → Step → Prop), (∀ s r, stepGuarantees R.constDuration s r → Q s r) →
      AllSteps (R.abs (R.init p)) run Q := by
    intro Q hQ k st hk
    exact hQ _ _ (hall k st hk)
  exact ⟨pick _ fun _ _ h => h.1, pick _ fun _ _ h => h.2.1, pick _ fun _ _ h => h.2.2.1,
    pick _ fun _ _ h => h.2.2.2.1, pick _ fun _ _ h => h.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.1, pick _ fun _ _ h => h.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.1, pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.1, pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.1, pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    pick _ fun _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- A degenerate realization cannot satisfy this: accepted and rejected programs exist, and every
    constructor of `Ref.Step` is emitted at a reachable step of some accepted program. -/
def Realization.NonVacuous (R : Realization) : Prop :=
  (∃ p, R.accepts p) ∧ (∃ p, ¬ R.accepts p) ∧
  ∀ r : Step, ∃ p, R.accepts p ∧ ∃ s e t r', Reaches (R.step p) (R.init p) s ∧ R.step p s e t ∧
    R.emit e = some r' ∧ r'.ctorIdx = r.ctorIdx

/-- The single claim of the whole model: the realization is non-degenerate and every finite run of an
    accepted program satisfies all per-step guarantees. -/
def Realization.Correct (R : Realization) : Prop :=
  R.NonVacuous ∧ ∀ p, R.accepts p → ∀ {u}, Reaches (R.step p) (R.init p) u →
    ∃ run : Run, R.abs u = State.after (R.abs (R.init p)) run ∧
      RunGuarantees R.constDuration (R.abs (R.init p)) run

/-- Non-degeneracy is the only extra premise: the run guarantee follows from the simulation alone. -/
theorem Realization.correct_of_nonVacuous (R : Realization) (h : R.NonVacuous) : R.Correct := by
  refine ⟨h, ?_⟩
  intro p hp u hrun
  exact Realization.guarantees R p hp hrun

end Gabbro.Core.Ref
