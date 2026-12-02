module

public import Core.Trusted.Simulation
public import Core.Trusted.Properties2

/-
  The single interface through which the whole of `Core` is judged. The machine of the language is not a
  second state beside `Ref`: its state IS the reference state together with the private control state of
  every context (code position, temporaries). Memory, handles, locks, clocks, the outside history and
  durability exist only in the reference state, so nothing a guarantee speaks about can change without a
  reference step, and no data can pass between contexts or to the outside except through it. Devices, DMA
  engines, the IOMMU and accelerator lanes are contexts: their tables and registers are cells, their effects
  are reference steps.

  The only premises are the hardware rows the program selects (`rows`, for every guarantee) and the
  fairness of hardware and host OS (`fair`, for progress only). Everything else outside the program may do
  anything: `outsideFree` obliges the machine to admit, for every accepted program, every answer to every
  question, every write of an outside party to every cell it can write, and a crash at every point. The
  outside step is not guarded: an accepted program must be safe against all of them, so a checker that
  lets a program through which an outside step can break leaves `stepsGuaranteed` unprovable. Declarations (`Decl`) are fixed per
  program; no guarantee reads a value the machine reports. Every guarantee is claimed for exactly the
  programs the checker accepts, and for each of them; the machine guards nothing, so a checker rule that
  admits an unsafe program leaves the proof of `stepsGuaranteed` impossible. This file holds definitions and statements
  only; their proofs live in `Trusted/Proofs/Ref/RealizationProofs`.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- All per-step guarantees of the reference machine at once, under the declarations `decl`. -/
def stepGuarantees (decl : Decl) (s : State) (r : Step) : Prop :=
  memorySafeAt s r ∧ toctouFreeAt s r ∧ leakFreeAt s r ∧ noDownFlowAt s r ∧ cryptoHygienicAt s r ∧
  erasureAt s r ∧ confinementAt s r ∧ lockDisciplineAt s r ∧ askProvenanceAt s r ∧
  ctEqDurAt decl.constDuration s r ∧ rightsOnlyShrinkAt s r ∧ raceStepProp s r ∧
  budgetStepProp decl.budget s r ∧ requiredAt s r ∧ crashConsistentAt decl s r ∧ clausesHoldAt decl s r ∧
  boundsMetAt decl s r ∧ faithfulAt s r ∧ outsideClearAt decl s r

/-- The guarantees of a run, as the named properties of `Properties` and `Properties2`. -/
structure RunGuarantees (decl : Decl) (init : State) (run : Run) : Prop where
  memorySafe : MemorySafe init run
  toctouFree : ToctouFree init run
  leakFree : LeakFree init run
  noDownFlow : NoDownFlow init run
  cryptoHygienic : CryptoHygienic init run
  erasure : Erasure init run
  confinement : Confinement init run
  lockDiscipline : LockDiscipline init run
  askProvenance : AskProvenance init run
  constTime : ConstTime decl.constDuration init run
  rightsOnlyShrink : RightsOnlyShrink init run
  raceFree : RaceFree init run
  budgetsMet : BudgetsMet decl.budget init run
  required : Required init run
  crashConsistent : CrashConsistent decl init run
  clausesHold : ClausesHold decl init run
  boundsMet : BoundsMet decl init run
  faithful : Faithful init run
  outsideCleared : OutsideCleared decl init run

/-- The state of a realised machine: the reference state, the only shared state, and the private control
    state of every context. -/
structure Sys (Local : Type) where
  ref : State
  ctl : Ctx → Local

/-- A machine of the language on `Ref`. A step of context `c` changes only the control state of `c`
    besides the reference state; a step of nobody changes no control state, except a crash, which restarts
    the contexts. Every step either performs exactly its emitted reference step on the reference state or
    leaves it unchanged. The machine does not guard its steps: an unsafe step of a program happens, and the
    outside acts freely. The guarantees are claimed for accepted programs only and for every one of them:
    under its hardware rows every visible step of an accepted program from a reachable state carries
    them, every outside behaviour is admitted, it never makes an error step, and under fair hardware and
    host a context of the program can always step until the run is final. `accepts` is the checker as a
    relation defined by rules, not a Boolean function; that it is decidable is a theorem. -/
structure Realization where
  Program : Type
  /-- A choice of the hardware and the host for a whole run. -/
  Hw : Type
  /-- The hardware rows the program selects hold of `h`: the only premise of every guarantee. -/
  rows : Program → Hw → Prop
  /-- Hardware and host OS are fair in `h`: the only further premise, used by progress alone. -/
  fair : Program → Hw → Prop
  Local : Type
  Ev : Type
  decl : Program → Decl
  initDom : Program → Ctx → Domain
  initCtl : Program → Ctx → Local
  step : Program → Hw → Sys Local → Option Ev → Sys Local → Prop
  emit : Option Ev → Option Step
  actor : Option Ev → Option Ctx
  isError : Ev → Prop
  final : Sys Local → Prop
  accepts : Program → Prop
  simulates : ∀ p h, Simulates (step p h) emit Sys.ref
  actorEmits : ∀ p h s e t r, step p h s e t → emit e = some r → r ≠ .crash → actor e = some r.ctx
  privateCtl : ∀ p h s e t c, step p h s e t → actor e ≠ some c → emit e ≠ some .crash → t.ctl c = s.ctl c
  stepsGuaranteed : ∀ p h, accepts p → rows p h → ∀ s, Reaches (step p h) ⟨State.empty (initDom p), initCtl p⟩ s →
    ∀ e t, step p h s e t → ∀ r, emit e = some r → stepGuarantees (decl p) s.ref r
  outsideFree : ∀ p h, accepts p → rows p h → ∀ s, Reaches (step p h) ⟨State.empty (initDom p), initCtl p⟩ s →
    ¬ final s →
    (∀ q, q ∈ s.ref.asked → ∀ payload, ∃ e t c m, step p h s e t ∧ emit e = some (.recv c m) ∧
        m.qid = q ∧ m.payload = payload) ∧
    (∃ e t, step p h s e t ∧ emit e = some .crash) ∧
    (∀ c cap cell off ty w v, (decl p).outside c = true → s.ref.ended c = false → Usable s.ref c cap →
        cap.write = true → s.ref.cells cap.loc = some cell → cell.layout off = some (ty, w) →
        ∃ e t ev a dur, step p h s e t ∧ emit e = some (.access c cap ev a dur) ∧ ev.kind = .write ∧
          ev.order = .rlx ∧ ev.loc = cap.loc + off ∧ ev.value = v)
  finalStops : ∀ p h s e t, final s → ¬ step p h s e t
  noError : ∀ p h, accepts p → rows p h → ∀ s, Reaches (step p h) ⟨State.empty (initDom p), initCtl p⟩ s →
    ∀ e t, step p h s e t → ∀ ev, e = some ev → ¬ isError ev
  progress : ∀ p h, accepts p → rows p h → fair p h →
    ∀ s, Reaches (step p h) ⟨State.empty (initDom p), initCtl p⟩ s → ¬ final s →
      ∃ e t c, step p h s e t ∧ actor e = some c ∧ (decl p).outside c = false

/-- The start of a program: the empty reference state and the initial control state. -/
def Realization.init (R : Realization) (p : R.Program) : Sys R.Local :=
  ⟨State.empty (R.initDom p), R.initCtl p⟩

/-- A degenerate realization cannot satisfy this: accepted and rejected programs exist, the hardware rows
    and fairness of every accepted program can hold together, and every constructor of `Ref.Step` is
    emitted at a reachable step of some accepted program under its rows. -/
def Realization.NonVacuous (R : Realization) : Prop :=
  (∃ p, R.accepts p) ∧ (∃ p, ¬ R.accepts p) ∧ (∀ p, R.accepts p → ∃ h, R.rows p h ∧ R.fair p h) ∧
  ∀ r : Step, ∃ p h, R.accepts p ∧ R.rows p h ∧ ∃ s e t r', Reaches (R.step p h) (R.init p) s ∧
    R.step p h s e t ∧ R.emit e = some r' ∧ r'.ctorIdx = r.ctorIdx

/-- The single claim of the whole model: the realization is non-degenerate and, under its hardware rows,
    every finite run of every accepted program reaches the reference state of exactly the reference run its
    own events emit, and that run satisfies all guarantees. -/
def Realization.Correct (R : Realization) : Prop :=
  R.NonVacuous ∧ ∀ p h, R.accepts p → R.rows p h → ∀ {es u}, ReachesBy (R.step p h) (R.init p) es u →
    u.ref = State.after (State.empty (R.initDom p)) (emitted R.emit es) ∧
      RunGuarantees (R.decl p) (State.empty (R.initDom p)) (emitted R.emit es)

end Gabbro.Core.Ref
