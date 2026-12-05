module

public import Core.Trusted.Code
public import Core.Trusted.DeclText
public import Core.Trusted.Reading
public import Core.Trusted.Platform.Hardware
public import Core.Trusted.Axiomatic.Thread
public import Core.Trusted.Axiomatic.Bounds
public import Core.Trusted.Ideal
public import Core.Trusted.Runs.Fair
public import Core.Trusted.Axiomatic.Secrecy
public import Core.Trusted.Axiomatic.Liveness
public import Core.Trusted.Axiomatic.Behaviour
public import Core.Trusted.Runs.Prob
public import Core.Trusted.Runs.ProbSecure
public import Core.Trusted.Runs.Compose
public import Core.Trusted.Runs.Shared
public import Core.Trusted.Runs.Forms
public import Core.Trusted.Axiomatic.Reach
public import Core.Trusted.Axiomatic.ProbB
public import Core.Trusted.Properties2
public import Core.Trusted.Axiomatic.Sites
public import Core.Trusted.Axiomatic.ComposeB
public import Core.Trusted.Axiomatic.IdealB

/-
  The goal over the trusted base. The model is the language: the code each program text elaborates to and
  the checker, both computable functions of the text (the guard refuses a goal theorem over a model that is
  not computed). The declarations, starting domains, releases and selected rows of the catalogue are read
  from the program text by the trusted base (`DeclText`), and every accepted program declares only in the
  listed forms. The language runs on both base machines itself: machine A executes the code operationally,
  machine B executes the same code as a set of event graphs, without A. Every leg is stated twice, once
  over A and once over B, so that an error in either machine shows against the other. The goal says, for every accepted
  program and every hardware choice the selected rows of the one catalogue (`catalogue`) admit: every run of A
  satisfies every guarantee of A and releases only where it declares; every run of A, read event by event,
  is an execution in B; every execution in B satisfies every guarantee of B, the declared memory limits,
  the labels of stored data, the declared clauses, the clearance of outside parties, the confinement of
  shares, the hold limits, the declared releases and typed memory; at every observer level, the runs of A and the
  executions of B are noninterferent: what the outside parties up to that level see, and when they see it
  (every domain delays every other unless time-partitioned), and what co-resident software probes of the
  timing cells it shares, could have happened with every secret input zero, and over A and over B every
  set of such observations is as likely whatever the secrets, under every scheduler and outside that decide
  from what the observer sees; the program refines its ideal run, in which every private stretch of a
  context runs as one indivisible unit, over A and over B (`IdealB`); on every infinite run of A on which hardware
  and host are fair, every started context of the program that has not ended advances again (a synchronising
  step, or waiting for the outside), unless the hardware or the host crashes the machine; every execution of B in which a
  context has acted and not ended extends without a crash to one in which it acts again; a program whose
  atomics are sequentially consistent and that reads no clock behaves in B as in A when the outside writes no
  memory (sequential consistency); a program that reads no clock behaves the same on every hardware choice
  of the same confinement, hash and kinds of faults (only durations differ), in A and in B (in B unless only the
  new choice is multi-copy atomic, which every run of A is anyway); and a program that declares itself deterministic sends the same messages
  for the same answers, in A and in B; and under every adversary, with the
  answers to declared random questions drawn by their declared weights, every declared bound on ending, on
  almost-sure ending and on the expected number of steps holds, and every declared private source is
  differentially private with its declared factor, over A (`Prob`) and over B (`ProbB`); and every context of a
  domain with a declared share advances within its share of rounds of a scheduler that is fair with a bound;
  and accepted programs linked by sessions they declare dually, running together, keep every session and
  never wait for each other in a cycle for ever, over A (`Compose`) and over B (`ComposeB`); every effect of
  a run comes from a site of the text that names it, over A (`Forms`) and over B (`Sites`); and a program that
  declares how many faults of the memory it masks masks them, in A and in B. The observers of noninterference are the
  outside parties and the program's domains up to the observer's level. The model is not degenerate (`NonVacuous`): the guarantees of A and of B,
  noninterference over A and over B, refinement of the ideal run over A and over B, progress over A and B, sequential
  consistency and determinism over A and over B are each broken by some refused program; for the other legs
  (probabilities, shares, composition, effects and faults) this statement claims no refusing program. The selected rows and the fairness of hardware and host are the only assumptions; the outside is
  free in both machines.
-/
@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- What the model of the language supplies: for every program text, the code it elaborates to, and the
    checker, both functions computed from the text. The declarations, the starting domains and the selected
    rows are not supplied by the model: the trusted base reads them from the text itself (`DeclText`). -/
structure CodeModel where
  /-- The code a program text elaborates to, before the declared devices are placed. -/
  elaborate : String → Code
  /-- The checker: it decides every program text. -/
  accepts : String → Bool
  /-- The site of the text that each code address performs, if any (`Forms`). -/
  siteOf : String → Nat → Option Nat

/-- The code of program `p`: its elaboration, with the program of every device the text declares placed by
    the trusted base from the declared device base on (`LibAB.withDevices`), each run by its context. -/
def CodeModel.code (M : CodeModel) (p : String) : Code :=
  Gabbro.Core.LibAB.withDevices (M.elaborate p) (deviceBaseOfText p) (devicesOfText p)

/-- The declarations of program `p`, read from its text. -/
def CodeModel.decl (_ : CodeModel) (p : String) : Decl := Decl.ofText p

/-- The domain every context of program `p` starts in, read from its text. -/
def CodeModel.initDom (_ : CodeModel) (p : String) : Ctx → Domain := domainsOfText p

/-- The rows of the catalogue program `p` selects, read from its text. -/
def CodeModel.rowsOf (_ : CodeModel) (p : String) : List Nat := rowsOfText p

/-- The selected rows of the one catalogue hold of the hardware choice `h`. -/
def CodeModel.rowsHold (M : CodeModel) (p : String) (h : Hw) : Prop :=
  ∀ i ∈ M.rowsOf p, (catalogue i).holds h

/-- A step of machine A running program `p` under hardware choice `h`. -/
def CodeModel.step (M : CodeModel) (p : String) (h : Hw) : CSys → Option CEv → CSys → Prop :=
  CStep (M.code p) (M.decl p) h

/-- The start of program `p` on machine A. -/
def CodeModel.init (M : CodeModel) (p : String) : CSys := codeInit (M.code p) (M.initDom p)

/-- The executions of B of program `p` under hardware choice `h`. -/
def CodeModel.execsB (M : CodeModel) (p : String) (h : Hw) : Execution → Prop :=
  ExecutionOf (M.code p) h (M.decl p).outside (M.initDom p)

/-- The runs of A of program `p` under hardware choice `h`, each read event by event as an execution. -/
def CodeModel.execsA (M : CodeModel) (p : String) (h : Hw) : Execution → Prop := fun x =>
  ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
    x = Execution.ofList (AB.readRun (State.empty (M.initDom p)) [] (emitted CEv.emit es)) (M.initDom p)

/-- The set of executions `E` of program `p` is noninterferent at observer level `ℓ` under the declared
    outside parties, clearances, releases and domain levels and the confinement of the hardware choice `h`. -/
def CodeModel.Secure (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) (E : Execution → Prop) : Prop :=
  NoninterferentAt E (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release (M.decl p).level
    h.isolated h.outsideTouches h.wall ℓ

/-- The run of A of program `p` along the trace `tr`, read event by event as an execution. -/
def CodeModel.readOf (M : CodeModel) (p : String) (tr : List (Option CEv × CSys)) : Execution :=
  Execution.ofList (AB.readRun (State.empty (M.initDom p)) [] (emitted CEv.emit (tr.map Prod.fst))) (M.initDom p)

/-- Noninterference over machine A at observer level `ℓ`: every run of A is matched by a run of A whose
    secrets at `ℓ` are zero, with the same timed inputs at `ℓ` and the same changes of the outside to the timing
    cells it shares, that the observer cannot tell apart: the same timed observations, and the same states
    of the shared timing cells as a co-resident party probes them. -/
def CodeModel.SecureA (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) : Prop :=
  ∀ tr, Trace (M.step p h) (M.init p) tr → ∃ tr', Trace (M.step p h) (M.init p) tr' ∧
    (M.readOf p tr').SecretsZero (M.decl p).outside ℓ ∧
    (M.readOf p tr').lowInputs (M.decl p).outside h.isolated ℓ = (M.readOf p tr).lowInputs (M.decl p).outside h.isolated ℓ ∧
    noiseOf tr' = noiseOf tr ∧
    (M.readOf p tr').lowOutputs (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
        (M.decl p).level h.isolated ℓ =
      (M.readOf p tr).lowOutputs (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
        (M.decl p).level h.isolated ℓ ∧
    sharedSeen h tr' = sharedSeen h tr

/-- What the observer at level `ℓ` sees of a run of A of program `p`: its timed observations and the states
    of the shared timing cells as co-resident software probes them. -/
noncomputable def CodeModel.lowObs (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) (tr : List Choice) :
    List (Obs × Nat) × List ((Nat → Option Nat) × Nat) :=
  ((M.readOf p tr).lowOutputs (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
      (M.decl p).level h.isolated ℓ, sharedSeen h tr)

/-- What the observer at level `ℓ` sees of a chain of executions of B of program `p`: the timed observations
    of the execution it has reached. -/
noncomputable def CodeModel.lowObsB (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) (hs : List Execution) :
    List (Obs × Nat) :=
  (lastExec (M.initDom p) hs).lowOutputs (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
    (M.decl p).level h.isolated ℓ

/-- The guarantees of the run of A of program `p` that takes the events `es`: every guarantee of A, and
    every release is declared, and the messages sent on every channel follow its declared protocol. -/
def CodeModel.AGuarantees (M : CodeModel) (p : String) (es : List (Option CEv)) : Prop :=
  RunGuarantees (M.decl p) (State.empty (M.initDom p)) (emitted CEv.emit es) ∧
    ReleasesDeclared (M.decl p) (State.empty (M.initDom p)) (emitted CEv.emit es) ∧
    ProtocolsKept (M.decl p).protocol (emitted CEv.emit es) ∧
    ReachKept (M.decl p) (State.empty (M.initDom p)) (emitted CEv.emit es)

/-- The guarantees of the execution `x` in B of program `p`: every guarantee of B, the declared memory
    limits, the labels of stored data, the declared clauses, the clearance of outside parties, the
    confinement of shares, the hold limits, the declared releases, typed memory, the declared protocols of
    channels and reach, and every question asked and every context spawned once per start. -/
def CodeModel.BGuarantees (M : CodeModel) (p : String) (x : Execution) : Prop :=
  Consistent x (M.decl p).constDuration (M.decl p).budget (M.decl p).recover ∧ MemoryWithin x (M.decl p).memLimit ∧
    StoresWithinLabel x ∧ ClausesKept x ∧ OutsideCleared x (M.decl p).outside (M.decl p).clearance ∧
    SharesConfined x ∧ HoldWithin x (M.decl p).holdLimit ∧ x.ReleasesDeclared (M.decl p).release ∧ Typed x ∧
    x.ProtocolsKept (M.decl p).protocol ∧ x.ReachKept (M.decl p).reach (M.decl p).outside ∧ AskOnce x ∧ SpawnOnce x

/-- On the infinite run `state`, `label` of program `p`, every started context of the program that has not
    ended advances again, unless the hardware or the host crashes the machine first. -/
def CodeModel.Progresses (M : CodeModel) (p : String) (state : Nat → CSys) (label : Nat → Option CEv) :
    Prop :=
  ∀ n c, (state n).ref.started c = true → (M.decl p).outside c = false → (state n).ref.ended c = false →
    ∃ m, n ≤ m ∧ (AdvancesAt (M.code p) state label m c ∨ label m = some (.env .crash))

/-- A reference step without its duration and without the value a clock showed: the ideal run takes the
    same steps in another order, so its timing may differ. -/
def Step.untimed : Step → Step
  | .alloc c base size label kind purpose _ layout exec => .alloc c base size label kind purpose 0 layout exec
  | .free c via _ => .free c via 0
  | .access c via ev a _ => .access c via ev a 0
  | .crypto c key nonce purpose algo _ => .crypto c key nonce purpose algo 0
  | .ctEq c a b _ => .ctEq c a b 0
  | .clockRead c _ => .clockRead c 0
  | .tick c _ => .tick c 0
  | r => r

/-- An event of a code run without durations and clock values. -/
def CEv.untimed : CEv → CEv
  | .act c r v _ _ _ => .act c (r.map Step.untimed) v 0 0 0
  | .spec c pc n _ _ => .spec c pc n 0 0
  | e => e

/-- The implementation machine of program `p` as the ideal construction reads it: a step of a program context
    is that context's step, the outside steps are the environment's, and a step is visible when another
    context or the outside can see it (`visibleTo`), so a unit is a whole private stretch of one context. -/
def impl (M : CodeModel) (p : String) (h : Hw) : IdealRun.Impl where
  State := CSys
  Label := CEv
  step u e v := ∃ e', M.step p h u e' v ∧ e'.map CEv.untimed = e
  actor := fun _ e => match e with
    | some (.act c ..) => some c
    | _ => none
  visible e := match e with
    | some (.act _ _ v _ _ _) => v
    | some (.env _) => true
    | some (.spec ..) => false
    | some (.noise _ _) => true
    | some (.glitch ..) => true
    | none => false
  error _ := False

/-- The model is not degenerate: accepted programs exist; for each of these legs a refused program exists
    that breaks it: a guarantee of A, a guarantee of B, noninterference over A and over B, refinement of the
    ideal run over A and over B, progress on a fair run of A, progress in B, sequential consistency, and
    determinism over A and over B; the
    selected rows of every accepted program can hold; and every kind of reference step is taken in some run
    of an accepted program on A, and every kind of event occurs in some execution of an accepted program in
    B. -/
def CodeModel.NonVacuous (M : CodeModel) : Prop :=
  (∃ p, M.accepts p) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
    ¬ M.AGuarantees p es) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ ∃ x, M.execsB p h x ∧ ¬ M.BGuarantees p x) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ ∃ ℓ, ¬ M.SecureA p h ℓ) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ ∃ ℓ, ¬ M.Secure p h ℓ (M.execsB p h)) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ ¬ IdealRun.RefinesIdeal (impl M p h) (M.init p)) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ ¬ IdealRun.RefinesIdeal (implB (M.execsB p h) (M.decl p).outside) []) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ ∃ state label,
    IsInfRun (M.code p) (M.decl p) h (M.init p) state label ∧ FairRun (M.code p) (M.decl p) h state label ∧
    ¬ M.Progresses p state label) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ ¬ ProgressesB (M.execsB p h) (M.decl p).outside) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ Code.ScOnly (M.code p) ∧ Code.ClockFree (M.code p) ∧
    ∃ x, M.execsB p h x ∧ x.NoOutsideWrites (M.decl p).outside ∧ ∀ y, M.execsA p h y → ¬ SameThreads Ev.untimed x y) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).deterministic = true ∧ h.cpuFaults = false ∧
    ¬ DeterministicRuns (M.execsA p h) (M.decl p).outside) ∧
  (∃ p h, ¬ M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).deterministic = true ∧ h.cpuFaults = false ∧
    ¬ DeterministicRuns (M.execsB p h) (M.decl p).outside) ∧
  (∀ p, M.accepts p → ∃ h, M.rowsHold p h) ∧
  (∀ r : Step, ∃ p h, M.accepts p ∧ M.rowsHold p h ∧ ∃ s e t r', Reaches (M.step p h) (M.init p) s ∧
    M.step p h s e t ∧ r' ∈ CEv.emit e ∧ r'.ctorIdx = r.ctorIdx) ∧
  ∀ e : Ev, ∃ p h, M.accepts p ∧ M.rowsHold p h ∧ ∃ x i e', M.execsB p h x ∧ x.event i = some e' ∧
    e'.ctorIdx = e.ctorIdx

/-- The goal over the trusted base for the model `M`, under the one catalogue of rows. -/
def GabbroGoal (M : CodeModel) : Prop :=
  M.NonVacuous ∧
  (∀ p, M.accepts p → DeclsWellFormed p) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → ∀ {es u}, ReachesBy (M.step p h) (M.init p) es u →
    M.AGuarantees p es) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → ∀ x, M.execsB p h x → M.BGuarantees p x) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → ∀ x, M.execsA p h x → M.execsB p h x) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → ∀ ℓ, M.SecureA p h ℓ ∧ M.Secure p h ℓ (M.execsB p h) ∧
    ProbNoninterferent (M.code p) (M.decl p) h (M.init p) ℓ (M.lowObs p h ℓ) ∧
    ProbNoninterferentB (M.execsB p h) (M.decl p) (M.initDom p) ℓ (M.lowObsB p h ℓ)) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → IdealRun.RefinesIdeal (impl M p h) (M.init p) ∧
    IdealRun.RefinesIdeal (implB (M.execsB p h) (M.decl p).outside) []) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → ∀ state label,
    IsInfRun (M.code p) (M.decl p) h (M.init p) state label → FairRun (M.code p) (M.decl p) h state label →
    M.Progresses p state label) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → ProgressesB (M.execsB p h) (M.decl p).outside) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → Code.ScOnly (M.code p) → Code.ClockFree (M.code p) →
    ∀ x, M.execsB p h x → (x.NoOutsideWrites (M.decl p).outside ∨ h.mca = true) →
      ∃ y, M.execsA p h y ∧ SameThreads Ev.untimed x y) ∧
  (∀ p h h', M.accepts p → M.rowsHold p h → M.rowsHold p h' → h.confined = h'.confined → h.hash = h'.hash →
    h.faults = h'.faults → h.cpuFaults = h'.cpuFaults → h.crashes = h'.crashes → Code.ClockFree (M.code p) →
    (∀ x, M.execsA p h x → ∃ y, M.execsA p h' y ∧ SameThreads Ev.untimed x y) ∧
    ((h'.mca = true → h.mca = true) → ∀ x, M.execsB p h x → ∃ y, M.execsB p h' y ∧ SameThreads Ev.untimed x y)) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → (M.decl p).deterministic = true → h.cpuFaults = false →
    DeterministicRuns (M.execsA p h) (M.decl p).outside ∧ DeterministicRuns (M.execsB p h) (M.decl p).outside) ∧
  (∀ p h, M.accepts p → M.rowsHold p h →
    ProbGuarantees (M.code p) (M.decl p) h (M.init p) ∧ ProbGuaranteesB (M.execsB p h) (M.decl p) (M.initDom p)) ∧
  (∀ p h, M.accepts p → M.rowsHold p h →
    SharesKept (M.code p) (M.decl p) h (M.init p) ∧
      SharesKeptB (M.execsB p h) (M.decl p).outside (M.decl p).share) ∧
  (∀ (ps : List String) (hs : Nat → Hw) w, (∀ p ∈ ps, M.accepts p) →
    (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) →
    DualSessions (fun k => M.decl (ps.getD k "")) ps.length w →
    SystemKept (fun k => M.code (ps.getD k "")) (fun k => M.decl (ps.getD k "")) hs ps.length w
      (fun k => M.init (ps.getD k "")) ∧
    SystemKeptB (fun k => M.execsB (ps.getD k "") (hs k)) (fun k => M.code (ps.getD k ""))
      (fun k => M.decl (ps.getD k "")) hs ps.length w) ∧
  (∀ p h, M.accepts p → M.rowsHold p h →
    EffectsFaithful (M.step p h) (M.init p) (sitesOf p) (M.siteOf p)
      (fun c => (devicesOfText p).any fun dv => dv.2.1 == c) ∧
    EffectsFaithfulB (M.execsB p h) (M.code p) h (M.decl p).outside (sitesOf p)
      (M.siteOf p) (fun c => (devicesOfText p).any fun dv => dv.2.1 == c)) ∧
  (∀ p h k pt, M.accepts p → M.rowsHold p h → (M.decl p).faults = some (k, pt) →
    FaultsMasked (M.execsA p h) k pt ∧ FaultsMasked (M.execsB p h) k pt)

end Gabbro.Core.Goal
