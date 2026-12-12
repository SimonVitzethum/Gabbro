module

public import Core.Trusted.Goal.Legs
public import Core.Trusted.Platform.Start

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The code of program `p`: its elaboration, with the program of every device the text declares placed by
    the trusted base from the declared device base on (`LibAB.withDevices`), each run by its context. -/
def CodeModel.code (M : CodeModel) (p : String) : Code :=
  Gabbro.Core.LibAB.withDevices (M.elaborate p) (deviceBaseOfText p) (devicesOfText p)

/-- The declarations of program `p`, read from its text. -/
def CodeModel.decl (_ : CodeModel) (p : String) : Decl := Decl.ofText p

/-- The domain every context of program `p` starts in, read from its text. -/
def CodeModel.initDom (_ : CodeModel) (p : String) : Ctx → Domain := domainsOfText p

/-- Address `pc` of program `p` lies on some way through its code from the entry of a context, whatever the
    values: an instruction that selects rows selects them only where a run can come to it. -/
def CodeModel.FlowReaches (M : CodeModel) (p : String) (pc : Nat) : Prop :=
  Code.StaticReach (M.code p) (fun a => ∃ c, (M.code p).entry c = a) pc

open Classical in
/-- The rows of the catalogue program `p` selects, read from its text; a program whose code computes a keyed
    hash or another keyed operation (`mac`, `crypto`, `wrap`) or creates a key cell, at an address some way through its code reaches, selects data-independent timing, the speculation barrier, speculation that follows the code and immunity
    to buffer sampling too (rows 5, 10, 12 and 15), since only there the operation shows nothing of its data, no
    transient run reaches a `mac` and shows its result, an oracle under the key, and no co-resident party samples
    a key from the buffers of the core. A program under a host contract with a blind path selects data-independent timing
    (row 5) and immunity to buffer sampling (row 15) too: only there does the processor move a payload the host leaves unseen without showing it, in time and in buffer traffic. A program that compares in constant time (`ctEq`) selects row 5 as well: the words a comparison
    reads reach no view of the hardware, so only on hardware whose time follows no value (no
    value-following prefetcher, a fixed clock) does the comparison's time show nothing of them; its
    footprint may still follow its result where the core samples its buffers, which the result shows anyway; and
it selects row 15 (no buffer sampling) as well, since the touch clause of row 5 binds only where sampling
is off. -/
noncomputable def CodeModel.rowsOf (M : CodeModel) (p : String) : List Nat :=
  rowsOfText p ++ (if (∃ pc r k d pu, M.FlowReaches p pc ∧ (M.code p).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, M.FlowReaches p pc ∧ (M.code p).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, M.FlowReaches p pc ∧ (M.code p).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, M.FlowReaches p pc ∧ (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, M.FlowReaches p pc ∧ (M.code p).instr pc = some (.allocS k st sz lb 1 pu ly ex) then [5, 10, 12, 15] else []) ++
    (if ∃ pc r a b, M.FlowReaches p pc ∧ (M.code p).instr pc = some (.ctEq r a b) then [5, 15] else []) ++
    (if ((S.osCatalogue (osOfText p)).map fun c => c.io.blind).getD false = true then [5, 15] else [])

/-- The selected rows of the one catalogue hold of the hardware choice `h`, and the host it stands for takes a
    send blindly exactly when the host contract the text selects states a blind path. A text whose selected rows
    no duration function satisfies together is refused by the checker; well-formedness alone does not exclude it. -/
def CodeModel.rowsHold (M : CodeModel) (p : String) (h : Hw) : Prop :=
  (∀ i ∈ M.rowsOf p, (catalogue i).holds h) ∧ h.PlatformOk ∧
    h.blindHost = ((S.osCatalogue (osOfText p)).map fun c => c.io.blind).getD false

/-- A step of machine A running program `p` under hardware choice `h`. -/
def CodeModel.step (M : CodeModel) (p : String) (h : Hw) : CSys → Option CEv → CSys → Prop :=
  CStep (M.code p) (M.decl p) h

/-- The reference state program `p` starts in: its starting domains and the durable region its text declares. -/
def CodeModel.start (M : CodeModel) (p : String) : State := State.empty (M.initDom p) (durableOfText p)

/-- The start of program `p` on machine A. -/
def CodeModel.init (M : CodeModel) (p : String) : CSys := codeInit (M.code p) (M.initDom p) (durableOfText p)

/-- Every entry `p` declares names an instruction below the device base, no two declared contexts share
    an entry, every context of the program (declared or not) starts at an instruction, and a context without
    a declared entry starts at the first program line: no context ever starts in device code, at another
    declared context's entry, in the header or in nothing. A declared entry line is also a form-start
    line of the rules' partition, so `Rules.ctxOf` finds the form beginning there for its context — the first
    declared at that address where empty templates collide, a collision `ImageKept`/`SRealises` refuse. -/
def CodeModel.EntryBound (M : CodeModel) (p : String) : Prop :=
  (∀ c l, (c, l) ∈ entriesOfText p → (M.decl p).device c = false →
    (M.code p).entry c = addrOfText p l ∧ addrOfText p l < deviceBaseOfText p ∧
      (M.code p).instr (addrOfText p l) ≠ none) ∧
  (∀ c₁ l₁ c₂ l₂, (c₁, l₁) ∈ entriesOfText p → (c₂, l₂) ∈ entriesOfText p → c₁ ≠ c₂ → l₁ ≠ l₂) ∧
  (∀ c, (M.decl p).device c = false → (∀ l, (c, l) ∉ entriesOfText p) →
    (M.code p).entry c = addrOfText p (headerLen p)) ∧
  (∀ c, (M.decl p).device c = false → (M.code p).instr ((M.code p).entry c) ≠ none) ∧
  (∀ c l, (c, l) ∈ entriesOfText p → l ∈ M.srules.formStartLines p)

/-- The executions of B of program `p` under hardware choice `h`: with the durable region its text declares, and
    every answer with the label its text declares for the question (the outside chooses the payload, a word, as
    in A's `OutsideStep`), and every write of an outside party a word. -/
def CodeModel.execsB (M : CodeModel) (p : String) (h : Hw) : Execution → Prop := fun x =>
  ExecutionOf (M.code p) h (M.decl p).outside (M.decl p).device (M.initDom p) x ∧ x.durRegion = durableOfText p ∧
    (∀ i c m, x.event i = some (.recv c m) → m.label = labelOfText p m.qid ∧ m.payload < 2 ^ 64) ∧
    (∀ i h e a d, x.event i = some (.access h e a d) → (M.decl p).outside e.ctx = true → e.value < 2 ^ 64) ∧
    (∀ i l v, x.event i = some (.fault l v) → v < 2 ^ 64) ∧
    ∀ i c base size gen owner label kind purpose dur ly, x.event i = some (.alloc c base size gen owner label kind purpose dur ly) →
      (M.decl p).outside c = true → label = (M.decl p).clearance c ∧ owner = M.initDom p c

/-- The runs of A of program `p` under hardware choice `h`, each read event by event as an execution. -/
def CodeModel.execsA (M : CodeModel) (p : String) (h : Hw) : Execution → Prop := fun x =>
  ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
    x = Execution.ofList (AB.readRun (M.start p) [] (emitted CEv.emit es)) (M.initDom p)
      (durableOfText p)

/-- The set of executions `E` of program `p` is noninterferent at observer level `ℓ` under the declared
    outside parties, clearances, releases and domain levels and the confinement of the hardware choice `h`. -/
def CodeModel.Secure (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) (E : Execution → Prop) : Prop :=
  NoninterferentAt E h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release (M.decl p).level
    h.isolated h.outsideTouches h.wall ℓ

/-- The run of A of program `p` along the trace `tr`, read event by event as an execution. -/
def CodeModel.readOf (M : CodeModel) (p : String) (tr : List (Option CEv × CSys)) : Execution :=
  Execution.ofList (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst))) (M.initDom p)
    (durableOfText p)

/-- Noninterference over machine A at observer level `ℓ`: every run of A is matched by a run of A whose
    secrets at `ℓ` are zero, with the same timed inputs at `ℓ`, the same changes of the outside to the timing
    cells it shares, faults of registers and starts of transient runs, that the observer cannot tell apart: the same timed observations, the same states
    of the shared timing cells as a co-resident party probes them, and the same contexts able to act after each
    step (the scheduler sees them, as in `lowObs`). -/
def CodeModel.SecureA (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) : Prop :=
  ∀ tr, Trace (M.step p h) (M.init p) tr → ∃ tr', Trace (M.step p h) (M.init p) tr' ∧
    (M.readOf p tr').SecretsZero (M.decl p).outside ℓ ∧
    (M.readOf p tr').lowInputs (M.decl p).outside h.isolated ℓ = (M.readOf p tr).lowInputs (M.decl p).outside h.isolated ℓ ∧
    noiseOf tr' = noiseOf tr ∧
    (M.readOf p tr').lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
        (M.decl p).level h.isolated ℓ =
      (M.readOf p tr).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
        (M.decl p).level h.isolated ℓ ∧
    sharedSeen h tr' = sharedSeen h tr ∧
    enabledSeen (M.code p) (M.decl p) h (M.init p) tr' = enabledSeen (M.code p) (M.decl p) h (M.init p) tr

/-- What the observer at level `ℓ` sees of a run of A of program `p`: its timed observations, the states of
    the shared timing cells as co-resident software probes them, and which contexts can act after each step
    (the scheduler, which never runs a context that cannot act, sees it). -/
noncomputable def CodeModel.lowObs (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) (tr : List Choice) :
    List (Obs × Nat) × List ((Nat → Option Nat) × Nat) × List (Ctx → Prop) :=
  ((M.readOf p tr).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
      (M.decl p).level h.isolated ℓ, sharedSeen h tr, enabledSeen (M.code p) (M.decl p) h (M.init p) tr)

/-- What the observer at level `ℓ` sees of a chain of executions of B of program `p`: the timed observations
    of the execution it has reached and, as over A, the timing cells it shares and which contexts can add an
    event after each step. -/
noncomputable def CodeModel.lowObsB (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) (hs : List Execution) :
    List (Obs × Nat) × List ((Nat → Option Nat) × Nat) × List (Ctx → Prop) :=
  ((lastExec (M.initDom p) hs).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
    (M.decl p).level h.isolated ℓ, (lastExec (M.initDom p) hs).sharedSeen h.outsideTouches h.wall,
    enabledSeenB (M.execsB p h) (M.decl p) (M.initDom p) hs)

/-- The contexts program `p` declares as devices: their liveness is the device's named assumption. -/
def deviceCtx (p : String) (c : Ctx) : Bool := (devicesOfText p).any fun dv => dv.2.1 == c

/-- The guarantees of the run of A of program `p` that takes the events `es`: every guarantee of A, its
    explicit forms of the guarantees B states separately, and every release is declared, the messages sent on
    every channel follow its declared protocol and reach, and a crash ends the memory of its start. -/
def CodeModel.AGuarantees (M : CodeModel) (p : String) (hw : Hw) (es : List (Option CEv)) : Prop :=
  RunGuarantees (M.decl p) (M.start p) (emitted CEv.emit es) hw ∧
    RunGuaranteesExtra (M.start p) (emitted CEv.emit es) ∧
    ReleasesDeclared (M.decl p) (M.start p) (emitted CEv.emit es) ∧
    ProtocolsKept (M.decl p).protocol (emitted CEv.emit es) ∧
    ReachKept { M.decl p with outside := fun c => (M.decl p).outside c || deviceCtx p c } (M.start p)
      (emitted CEv.emit es) ∧
    CrashScoped (durableOfText p) (M.decl p).outside (M.start p) (emitted CEv.emit es) ∧
    SwitchesDeclared (M.decl p) (M.start p) (emitted CEv.emit es)

/-- The guarantees of the execution `x` in B of program `p`: every guarantee of B, the declared memory
    limits, the labels of stored data, the declared clauses, the clearance of outside parties, the
    confinement of shares, the hold limits, the declared releases, typed memory, the declared protocols of
    channels and reach, every question asked and every context spawned once per start (and forced out only by its spawner), one rank per lock,
    erasures ordered with every access to their cell, and a crash ends the memory of its start. -/
def CodeModel.BGuarantees (M : CodeModel) (p : String) (hw : Hw) (x : Execution) : Prop :=
  Consistent x (M.decl p).constDuration (M.decl p).budget (M.decl p).recover (M.decl p).outside ∧ MemoryWithin x (M.decl p).memLimit ∧
    StoresWithinLabel x ∧ ClausesKept x ∧ OutsideCleared x hw (M.decl p).outside (M.decl p).clearance ∧
    SharesConfined x ∧ HoldWithin x (M.decl p).holdLimit ∧ x.ReleasesDeclared (M.decl p).release ∧ Typed x ∧
    x.ProtocolsKept (M.decl p).protocol ∧ x.ReachKept (M.decl p).reach (fun c => (M.decl p).outside c || deviceCtx p c) ∧ AskOnce x ∧ SpawnsConfined x (M.decl p).device ∧
    LockRanked x ∧ ErasesOrdered x ∧ CrashScoped x (M.decl p).outside (durableOfText p) ∧
    x.SwitchesDeclared (M.decl p).switches

/-- The legs of A for program `p` along the events `es`, one by one. -/
def CodeModel.AList (M : CodeModel) (p : String) (hw : Hw) (es : List (Option CEv)) : List Prop :=
  let i := M.start p
  let r := emitted CEv.emit es
  let d := M.decl p
  [MemorySafe i r, ToctouFree i r, LeakFree i r, Gabbro.Core.Ref.NoDownFlow i r, CryptoHygienic i r,
   Gabbro.Core.Ref.Erasure d.outside i r, Confinement i r, Gabbro.Core.Ref.LockDiscipline i r,
   Gabbro.Core.Ref.AskProvenance i r, Gabbro.Core.Ref.ConstTime d.constDuration i r,
   Gabbro.Core.Ref.RaceFree i r, Gabbro.Core.Ref.BudgetsMet d.budget i r, Gabbro.Core.Ref.Required i r,
   Gabbro.Core.Ref.CrashConsistent d i r, CrashImages d i r, ClausesHold i r, BoundsMet d i r, Faithful i r,
   Gabbro.Core.Ref.OutsideCleared d hw i r, DisjointRun i r, LockExclusiveRun r, TypedRun i r, AskOnceRun i r,
   SpawnOnceRun i r, StoresWithinLabelRun i r, SharesConfinedRun i r, ReadsFromRealRun i r,
   ReleasesDeclared d i r, Gabbro.Core.Axiomatic.ProtocolsKept d.protocol r, Gabbro.Core.Ref.ReachKept { d with outside := fun c => d.outside c || deviceCtx p c } i r,
   Gabbro.Core.Ref.CrashScoped (durableOfText p) d.outside i r, Gabbro.Core.Ref.SwitchesDeclared d i r]

/-- The legs of A that hold on every run of A by the construction of the machine, so no program breaks them:
    constant time is the selected row `compare` (index 9), events are faithful and reads name real writes
    because the code reads what memory holds and the outside only writes (indices 17 and 26), and the cells
    that are not freed lie apart because the allocator and the outside create a cell only apart from them
    (index 19, as B's index 3), and the answer an effect rests on is the newest one the context received
    because the code takes it as `newestReceived` at the effect (index 1, as B's index 5). They stay
    legs of the goal; the predicates themselves are broken by step lists in `Proofs.Ref`. -/
def aBuiltIn : List Nat := [1, 9, 17, 19, 26]

/-- The legs of B that hold on every execution of B by its construction (`ExecutionOf`): well-formedness,
    disjoint cells, exclusive locks and real reads-from are part of the runtime (indices 0, 3, 17, 18),
    constant time is the selected row `compare` (index 10), and the answer an effect rests on is the newest
    the context received, as `AuthIdx` picks it (index 5). -/
def bBuiltIn : List Nat := [0, 3, 5, 10, 17, 18]

/-- The legs of B for program `p` on the execution `x`, one by one. -/
def CodeModel.BList (M : CodeModel) (p : String) (hw : Hw) (x : Execution) : List Prop :=
  let d := M.decl p
  [x.WellFormed, Spatial x, Temporal x, Gabbro.Core.Axiomatic.Disjoint x, Gabbro.Core.Axiomatic.RaceFree x,
   Gabbro.Core.Axiomatic.Current x, NoLeak x, Confined x, Gabbro.Core.Axiomatic.LockDiscipline x,
   Gabbro.Core.Axiomatic.AskProvenance x, Gabbro.Core.Axiomatic.ConstTime x d.constDuration,
   Gabbro.Core.Axiomatic.NoDownFlow x, CryptoHygiene x, Gabbro.Core.Axiomatic.Erasure x d.outside,
   Gabbro.Core.Axiomatic.BudgetsMet x d.budget, Gabbro.Core.Axiomatic.Required x,
   Gabbro.Core.Axiomatic.CrashConsistent x d.recover, LockExclusive x, ReadsFromReal x, MemoryWithin x d.memLimit,
   StoresWithinLabel x, ClausesKept x, Gabbro.Core.Axiomatic.OutsideCleared x hw d.outside d.clearance,
   SharesConfined x, HoldWithin x d.holdLimit, x.ReleasesDeclared d.release, Typed x, x.ProtocolsKept d.protocol,
   x.ReachKept d.reach (fun c => d.outside c || deviceCtx p c), AskOnce x, SpawnsConfined x d.device, LockRanked x, ErasesOrdered x,
   Gabbro.Core.Axiomatic.CrashScoped x d.outside (durableOfText p), x.SwitchesDeclared d.switches]

/-- On the infinite run `state`, `label` of program `p` with finitely many faults (a fairness premise of the
    hardware), every started context of the program (no device) that has not ended advances again, unless the
    hardware or the host crashes the machine first. -/
def CodeModel.Progresses (M : CodeModel) (p : String) (state : Nat → CSys) (label : Nat → Option CEv) :
    Prop :=
  (∃ N, ∀ m, N ≤ m → (∀ l v, label m ≠ some (.env (.fault l v))) ∧ ∀ c pc r v cap, label m ≠ some (.glitch c pc r v cap)) →
  ∀ n c, (state n).ref.started c = true → (M.decl p).outside c = false → deviceCtx p c = false →
    (state n).ref.ended c = false → ∃ m, n ≤ m ∧ (AdvancesAt (M.code p) (deviceCtx p) (M.decl p).outside state label m c ∨ label m = some (.env .crash) ∨
      (state m).ref.ended c = true)

/-- Every context of program `p` (no device) that a run reached started and not ended waits for the outside or
    can go on, without a crash and without a fault of memory or of a register, to a synchronising step, as B's
    first progress conjunct: a context that only spins on what it has taken never continues, and a fault is
    never the way out of a loop. -/
def CodeModel.Continues (M : CodeModel) (p : String) (h : Hw) : Prop :=
  ∀ es u c, ReachesBy (M.step p h) (M.init p) es u → u.ref.started c = true → (M.decl p).outside c = false →
    deviceCtx p c = false → u.ref.ended c = false → Waiting (M.code p) (deviceCtx p) u c ∨ ∃ es' u' r v d cell w t,
      ReachesBy (M.step p h) u es' u' ∧ some (.env .crash) ∉ es' ∧ (∀ l v, some (.env (.fault l v)) ∉ es') ∧
      (∀ c' pc r' v' cap, some (.glitch c' pc r' v' cap) ∉ es') ∧ M.step p h u' (some (CEv.act c (some r) v d cell w)) t ∧
      r.synchronizes (M.decl p).outside = true ∧ r.givesFresh u'.ref

/-- A reference step without its duration and the indices of other events it names: the ideal run takes the
    same steps in another order, so its timing and its indices may differ (a clock is the environment's input
    there, `impl`). -/
def Step.untimed : Step → Step
  | .alloc c base size label kind purpose _ layout exec => .alloc c base size label kind purpose 0 layout exec
  | .allocFail c size label kind purpose _ layout exec => .allocFail c size label kind purpose 0 layout exec
  | .free c via _ => .free c via 0
  | .access c via ev a _ => .access c via { ev with rf := none } a 0
  | .crypto c key nonce purpose algo _ => .crypto c key nonce purpose algo 0
  | .ctEq c a b _ => .ctEq c a b 0
  | .tick c _ => .tick c 0
  | r => r

/-- An event of a code run without durations and clock values. -/
def CEv.untimed : CEv → CEv
  | .act c r v _ _ _ => .act c (r.map Step.untimed) v 0 0 0
  | .spec c pc n _ _ sc => .spec c pc n 0 0 sc
  | e => e

/-- A step of a context in `u` reads what steps of others write, or others read what it writes: a take or a
    pick (the messages and handles that arrived), an allocation or a release (which cells are free), and a
    store to durable memory (which the cache and a crash read). -/
def readsOthers (code : Code) (u : CSys) : CEv → Bool
  | .act _ (some (.alloc ..)) .. | .act _ (some (.allocFail ..)) .. | .act _ (some (.free ..)) .. => true
  | .act _ (some (.access _ _ ev _ _)) .. => ev.kind.writes && u.ref.inDurable ev.loc
  | .act c none .. => match code.instr (u.ctl c).pc with
    | some (.take ..) | some (.pick ..) => true
    | _ => false
  | _ => false

/-- A reference step creates, ends or accesses the cell or word at `a` (an allocation over it, a release,
    erasure or access at its base or word, or the end of a context). -/
def Step.touchesAt : Step → Nat → Bool
  | .alloc _ base size .., a => decide (base ≤ a ∧ a < base + size)
  | .free _ via _, a => via.loc == a
  | .access _ _ ev _ _, a => ev.loc == a
  | .erase _ via, a => via.loc == a
  | .endCtx _, _ => true
  | _, _ => false

/-- The implementation machine of `(code, decl, hw)` as the ideal construction reads it: a step of a program
    context is that context's step, the outside steps are the environment's, and a step is visible when
    another context or the outside can see it (`visibleTo`) or it reads what others write (`readsOthers`),
    so a unit is a whole private stretch of one context; a transient run is a probe of its context; a fault
    is an error step of the environment, which may strike inside a unit; a forced exit and a crash are
    visible; two states are equivalent when reference state, controls and timing cells agree and the
    timelines (which the wall clock reads) agree as multisets. -/
def implOf (code : Code) (decl : Decl) (hw : Hw) : IdealRun.Impl where
  State := CSys
  Label := CEv × Bool
  step u e v := ∃ e' w, CStep code decl { hw with isolated := fun _ => false, wall := w } u e' v ∧
    e = e'.map fun x => (CEv.untimed x, readsOthers code u x)
  actor := fun _ e => match e with
    | some (.act c .., _) => some c
    | _ => none
  visible e := match e with
    | some (.act _ (some (.preempt ..)) .., _) => true
    | some (.act _ _ v _ _ _, b) => v || b
    | some (.env (.fault ..), _) => false
    | some (.env _, _) => true
    | some (.spec .., _) => false
    | some (.noise _ _, _) => true
    | some (.glitch .., _) => false
    | none => false
  error e := match e with
    | some (.env (.fault ..), _) | some (.glitch .., _) => true
    | _ => false
  probe e := match e with
    | some (.spec c .., _) => some c
    | _ => none
  equiv a b := a.ref = b.ref ∧ a.ctl = b.ctl ∧ a.uarch = b.uarch ∧ a.timeline.Perm b.timeline
  equiv_refl _ := ⟨rfl, rfl, rfl, List.Perm.refl _⟩
  faultLoc e := match e with
    | some (.env (.fault l _), _) => some l
    | _ => none
  touches e a := match e with
    | some (.act _ (some r) .., _) => Step.touchesAt r a
    | some (.env (.fault l _), _) => l == a
    | some (.env (.writeBack l), _) => l == a
    | _ => false
  strikes e := match e with
    | some (.glitch c .., _) => some c
    | _ => none
  forces := fun e => match e with
    | some (.act _ (some (.preempt _ c')) .., _) => some c'
    | _ => none
  endsAll e := match e with
    | some (.env .crash, _) => true
    | _ => false
  forces_visible := by
    intro l c h
    cases l with
    | none => cases h
    | some p =>
        obtain ⟨e, v⟩ := p
        cases e with
        | act c r vis d cell w =>
            cases r with
            | none => cases h
            | some s => cases s <;> first | rfl | cases h
        | env x => cases h
        | spec c pc n cell w sc => cases h
        | noise cell w => cases h
        | glitch c pc r v cap => cases h
  endsAll_visible := by
    intro l h
    cases l with
    | none => cases h
    | some p =>
        obtain ⟨e, v⟩ := p
        cases e with
        | act c r vis d cell w => cases h
        | env x => cases x <;> first | rfl | cases h
        | spec c pc n cell w sc => cases h
        | noise cell w => cases h
        | glitch c pc r v cap => cases h

/-- The implementation machine of program `p` as the ideal construction reads it (`implOf`). -/
def impl (M : CodeModel) (p : String) (h : Hw) : IdealRun.Impl := implOf (M.code p) (M.decl p) h

end Gabbro.Core.Goal
