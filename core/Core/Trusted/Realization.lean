module

public import Core.Trusted.Simulation
public import Core.Trusted.Properties2

/-
  The single interface through which the whole of `Core` is judged. The base defines an ideal model
  and its runs, independent of any surface syntax: an `IdealProgram` is a control state and the
  reference steps it may take there. Everything syntax-like is mapped onto that model outside the
  base by the field `image`, and a realization says that the system's steps follow the image. The
  statement `Realization.Correct` is the whole claim: for an accepted program, every finite system
  run follows an allowed ideal run that satisfies all per-step guarantees. Whatever else `Core`
  defines matters for correctness only as far as the kernel needs it to construct a realization.
  `Realization.NonVacuous` rules out degenerate instances. This file holds definitions and
  statements only; their proofs live in `Trusted/Proofs/Ref/RealizationProofs`.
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

/-- An ideal program: a control state and the reference steps it may take at that state. -/
structure IdealProgram where
  Ctrl : Type
  start : Ctrl
  next : Ctrl → State → Step → Ctrl → Prop

/-- An ideal program is safe when every step it allows satisfies all per-step guarantees. -/
def IdealProgram.Safe (P : IdealProgram) (d : Nat) : Prop :=
  ∀ c s r c', P.next c s r c' → stepGuarantees d s r

/-- The runs an ideal program allows, starting at control `c` and state `s`. -/
inductive IdealProgram.Runs (P : IdealProgram) : P.Ctrl → State → Run → Prop where
  | nil (c : P.Ctrl) (s : State) : Runs P c s []
  | cons {c : P.Ctrl} {s : State} {r : Step} {c' : P.Ctrl} {run : Run}
      (hnext : P.next c s r c') (hrun : Runs P c' (Step.apply s r) run) : Runs P c s (r :: run)

/-- A realization of the language on top of the reference machine. A system step either performs exactly
    the reference step its image allows at the current control state, or is invisible and keeps both the
    projection and the control state. -/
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
  image : Program → IdealProgram
  control : ∀ p, Sys → (image p).Ctrl
  startsAtStart : ∀ p, control p (init p) = (image p).start
  refines : ∀ p s e t, step p s e t →
    (∃ r, emit e = some r ∧ abs t = Step.apply (abs s) r ∧
      (image p).next (control p s) (abs s) r (control p t)) ∨
    (emit e = none ∧ abs t = abs s ∧ control p t = control p s)
  imageSafe : ∀ p, accepts p → (image p).Safe constDuration

/-- A degenerate realization cannot satisfy this: accepted and rejected programs exist, and every
    constructor of `Ref.Step` is emitted at a reachable step of some accepted program. -/
def Realization.NonVacuous (R : Realization) : Prop :=
  (∃ p, R.accepts p) ∧ (∃ p, ¬ R.accepts p) ∧
  ∀ r : Step, ∃ p, R.accepts p ∧ ∃ s e t r', Reaches (R.step p) (R.init p) s ∧ R.step p s e t ∧
    R.emit e = some r' ∧ r'.ctorIdx = r.ctorIdx

/-- The single claim of the whole model: the realization is non-degenerate and every finite run of an
    accepted program follows an allowed ideal run that satisfies all per-step guarantees. -/
def Realization.Correct (R : Realization) : Prop :=
  R.NonVacuous ∧ ∀ p, R.accepts p → ∀ {u}, Reaches (R.step p) (R.init p) u →
    ∃ run : Run, (R.image p).Runs (R.image p).start (R.abs (R.init p)) run ∧
      R.abs u = State.after (R.abs (R.init p)) run ∧
      RunGuarantees R.constDuration (R.abs (R.init p)) run

end Gabbro.Core.Ref
