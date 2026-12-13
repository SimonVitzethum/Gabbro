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

open Classical in
/-- The rows of the catalogue program `p` selects, read from its text, and those every keyed operation or
    constant-time comparison anywhere in its code selects: a transient run can reach any instruction of the
    code, dead ones too, so an instruction selects its rows wherever it lies. -/
noncomputable def CodeModel.rowsOf (M : CodeModel) (p : String) : List Nat :=
  rowsOfText p ++ (if (∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb 1 pu ly ex) then [5, 10, 12, 15] else []) ++
    (if ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b) then [5, 15] else []) ++
    (if ((S.osCatalogue (osOfText p)).map fun c => c.io.blind).getD false = true then [5, 15] else [])

/-- The selected rows hold of `h`, and its host takes a send blindly exactly when the selected host
    contract states a blind path. -/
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

/-- Every declared entry names an instruction below the device base, no two declared contexts share an entry
    address, every context of the program starts below the device base and at an instruction, a context
    without a declared entry starts at the first program line, and every declared entry line is a form-start
    line. -/
def CodeModel.EntryBound (M : CodeModel) (p : String) : Prop :=
  (∀ c l, (c, l) ∈ entriesOfText p → (M.decl p).device c = false →
    (M.code p).entry c = addrOfText p l ∧ addrOfText p l < deviceBaseOfText p ∧
      (M.code p).instr (addrOfText p l) ≠ none) ∧
  (∀ c₁ l₁ c₂ l₂, (c₁, l₁) ∈ entriesOfText p → (c₂, l₂) ∈ entriesOfText p → c₁ ≠ c₂ →
    addrOfText p l₁ ≠ addrOfText p l₂) ∧
  (∀ c, (M.decl p).device c = false → (M.code p).entry c < deviceBaseOfText p) ∧
  (∀ c, (M.decl p).device c = false → (∀ l, (c, l) ∉ entriesOfText p) →
    (M.code p).entry c = addrOfText p (headerLen p)) ∧
  (∀ c, (M.decl p).device c = false → (M.code p).instr ((M.code p).entry c) ≠ none) ∧
  (∀ c l, (c, l) ∈ entriesOfText p → l ∈ M.srules.formStartLines p)

/-- The executions of B of program `p` under `h`, with its durable region, answers labelled as its text
    declares (payloads words, as in A's `OutsideStep`) and outside writes words. -/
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

/-- Noninterference over A at `ℓ`: every run is matched by a secret-free one with the same timed inputs,
    timing-cell changes, register faults and transient starts; steps are not compared, only enabled changes.
    Every extension of a run is matched by a secret-free extension of its match, and conversely every
    extension of the secret-free match by an extension of the run. -/
def CodeModel.SecureA (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) : Prop :=
  ∀ tr, Trace (M.step p h) (M.init p) tr → ∃ tr', Trace (M.step p h) (M.init p) tr' ∧
    (M.readOf p tr').SecretsZero (M.decl p).outside ℓ ∧
    (M.readOf p tr').lowInputs (M.decl p).outside h.wall h.isolated ℓ = (M.readOf p tr).lowInputs (M.decl p).outside h.wall h.isolated ℓ ∧
    noiseOf tr' = noiseOf tr ∧
    (M.readOf p tr').lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
        (M.decl p).level h.isolated ℓ =
      (M.readOf p tr).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
        (M.decl p).level h.isolated ℓ ∧
    sharedSeen h tr' = sharedSeen h tr ∧
    enabledChanges (M.code p) (M.decl p) h (M.init p) ℓ tr' = enabledChanges (M.code p) (M.decl p) h (M.init p) ℓ tr ∧
    (∀ z, Trace (M.step p h) (M.init p) z → (∃ suf, tr ++ suf = z) → ∃ z', Trace (M.step p h) (M.init p) z' ∧ (∃ suf', tr' ++ suf' = z') ∧
      (M.readOf p z').SecretsZero (M.decl p).outside ℓ ∧
      (M.readOf p z').lowInputs (M.decl p).outside h.wall h.isolated ℓ = (M.readOf p z).lowInputs (M.decl p).outside h.wall h.isolated ℓ ∧
      noiseOf z' = noiseOf z ∧
      (M.readOf p z').lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release (M.decl p).level h.isolated ℓ = (M.readOf p z).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release (M.decl p).level h.isolated ℓ ∧
      sharedSeen h z' = sharedSeen h z ∧ enabledChanges (M.code p) (M.decl p) h (M.init p) ℓ z' = enabledChanges (M.code p) (M.decl p) h (M.init p) ℓ z) ∧
    (∀ z', Trace (M.step p h) (M.init p) z' → (∃ suf', tr' ++ suf' = z') → ∃ z, Trace (M.step p h) (M.init p) z ∧ (∃ suf, tr ++ suf = z) ∧
      (M.readOf p z').lowInputs (M.decl p).outside h.wall h.isolated ℓ = (M.readOf p z).lowInputs (M.decl p).outside h.wall h.isolated ℓ ∧
      noiseOf z' = noiseOf z ∧
      (M.readOf p z').lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release (M.decl p).level h.isolated ℓ = (M.readOf p z).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release (M.decl p).level h.isolated ℓ ∧
      sharedSeen h z' = sharedSeen h z ∧ enabledChanges (M.code p) (M.decl p) h (M.init p) ℓ z' = enabledChanges (M.code p) (M.decl p) h (M.init p) ℓ z)

/-- What the observer at `ℓ` sees of an A run: timed observations, shared timing cells, enabled changes, inputs. -/
noncomputable def CodeModel.lowObs (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) (tr : List Choice) :
    List (Obs × Nat) × List ((Nat → Option Nat) × Nat) × List ((Ctx → Prop) × Nat) × List (Input × Nat) :=
  ((M.readOf p tr).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release (M.decl p).level h.isolated ℓ, sharedSeen h tr, enabledChanges (M.code p) (M.decl p) h (M.init p) ℓ tr, (M.readOf p tr).lowInputs (M.decl p).outside h.wall h.isolated ℓ)

/-- What the observer at `ℓ` sees of a B chain: timed observations, shared timing cells, enabled changes, inputs. -/
noncomputable def CodeModel.lowObsB (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) (hs : List Execution) :
    List (Obs × Nat) × List ((Nat → Option Nat) × Nat) × List ((Ctx → Prop) × Nat) × List (Input × Nat) :=
  ((lastExec (M.initDom p) hs).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release (M.decl p).level h.isolated ℓ, (lastExec (M.initDom p) hs).sharedSeen h.outsideTouches h.wall, enabledChangesB (M.execsB p h) (M.decl p) h.wall h.isolated ℓ (M.initDom p) hs, (lastExec (M.initDom p) hs).lowInputs (M.decl p).outside h.wall h.isolated ℓ)

/-- The contexts program `p` declares as devices: their liveness is the device's named assumption. -/
def deviceCtx (p : String) (c : Ctx) : Bool := (devicesOfText p).any fun dv => dv.2.1 == c

/-- The guarantees of the A run taking `es`: every guarantee of A and of B stated separately, declared
    releases, channel protocols and reach, crash scoping. -/
def CodeModel.AGuarantees (M : CodeModel) (p : String) (hw : Hw) (es : List (Option CEv)) : Prop :=
  RunGuarantees (M.decl p) (M.start p) (emitted CEv.emit es) hw ∧
    RunGuaranteesExtra (M.start p) (emitted CEv.emit es) ∧
    ReleasesDeclared (M.decl p) (M.start p) (emitted CEv.emit es) ∧
    ProtocolsKept (M.decl p).protocol (emitted CEv.emit es) ∧
    ReachKept { M.decl p with outside := fun c => (M.decl p).outside c || deviceCtx p c } (M.start p)
      (emitted CEv.emit es) ∧
    CrashScoped (durableOfText p) (M.decl p).outside (M.start p) (emitted CEv.emit es) ∧
    SwitchesDeclared (M.decl p) (M.start p) (emitted CEv.emit es)

/-- The guarantees of the B execution `x` of program `p`: every guarantee of B and the declared limits,
    labels, clauses, clearances, confinements, holds, releases, typing, channel protocols and reach,
    asked-once and spawned-once contexts, lock ranks, ordered erasures, crash scoping and declared switches. -/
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

/-- The legs of A that hold by the construction of the machine: newest-answer (1, as B's 5), constant time
    (9, the `compare` row), faithful events and real reads-from (17, 26), and disjointness (19, as B's 3). -/
def aBuiltIn : List Nat := [1, 9, 17, 19, 26]

/-- The legs of B that hold by `ExecutionOf`: well-formedness, disjoint cells, exclusive locks and real
    reads-from (0, 3, 17, 18), constant time (10, the `compare` row), newest answer (5). -/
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

/-- On the infinite run `state`, `label` of program `p` with finitely many faults and crashes (a fairness premise of the
    hardware), every started context of the program (no device) that has not ended advances again, unless it is ended or the machine crashes between the anchor and the advance. -/
def CodeModel.Progresses (M : CodeModel) (p : String) (state : Nat → CSys) (label : Nat → Option CEv) :
    Prop :=
  (∃ N, ∀ m, N ≤ m → (∀ l v, label m ≠ some (.env (.fault l v))) ∧ (∀ c pc r v cap, label m ≠ some (.glitch c pc r v cap)) ∧ label m ≠ some (.env .crash)) →
  ∀ n c, (state n).ref.started c = true → (M.decl p).outside c = false → deviceCtx p c = false →
    (state n).ref.ended c = false → ∃ m, n ≤ m ∧ (AdvancesAt (M.code p) (deviceCtx p) (M.decl p).outside state label m c ∨
      (state m).ref.ended c = true ∨ ∃ t, n ≤ t ∧ t ≤ m ∧ label t = some (.env .crash))

/-- Every reached, started, unended non-device context waits for the outside or reaches a synchronising
    step without a crash or fault (a fault is never the way out of a loop). -/
def CodeModel.Continues (M : CodeModel) (p : String) (h : Hw) : Prop :=
  ∀ es u c, ReachesBy (M.step p h) (M.init p) es u → u.ref.started c = true → (M.decl p).outside c = false →
    deviceCtx p c = false → u.ref.ended c = false → Waiting (M.code p) (deviceCtx p) u c ∨ ∃ es' u' r v d cell w t,
      ReachesBy (M.step p h) u es' u' ∧ some (.env .crash) ∉ es' ∧ (∀ l v, some (.env (.fault l v)) ∉ es') ∧
      (∀ c' pc r' v' cap, some (.glitch c' pc r' v' cap) ∉ es') ∧ M.step p h u' (some (CEv.act c (some r) v d cell w)) t ∧
      r.synchronizes (M.decl p).outside = true ∧ r.givesFresh u'.ref

/-- A reference step without duration and the indices of other events it names (the ideal run reorders). -/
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

/-- A step in `u` reads what others write or others read what it writes: take/pick, allocation/release,
    or a durable store. -/
def readsOthers (code : Code) (u : CSys) : CEv → Bool
  | .act _ (some (.alloc ..)) .. | .act _ (some (.allocFail ..)) .. | .act _ (some (.free ..)) .. => true
  | .act _ (some (.access _ _ ev _ _)) .. => ev.kind.writes && u.ref.inDurable ev.loc
  | .act c none .. => match code.instr (u.ctl c).pc with
    | some (.take ..) | some (.pick ..) => true
    | _ => false
  | _ => false

/-- A reference step creates, ends or accesses the cell or word at `a`. A whole-cell step names only
    its base (`Cap` carries no extent): it touches every `a` from its base up. -/
def Step.touchesAt (r : Step) (a : Nat) : Bool :=
  match r with
  | .alloc _ base size .. => decide (base ≤ a ∧ a < base + size)
  | .free _ via _ | .erase _ via | .persist _ via | .quarantine _ via | .revoke _ via | .protect _ via
    | .grant _ _ via _ | .share _ _ via => via.loc ≤ a
  | .access _ _ ev _ _ => ev.loc == a
  | .crypto _ key nonce .. => key.loc ≤ a || (match nonce with | some l => l == a | none => false)
  | .wrap _ key dest => key.loc ≤ a || dest == a
  | .ctEq _ x y _ => x.loc == a || y.loc == a
  | .fault l _ => l == a
  | .writeBack l => l == a
  | .endCtx _ | .preempt _ _ | .spec .. | .switchDomain .. => true
  | _ => false

/-- A reference step of another context writes memory or ends a cell (`Step.touchesAt` in substance). -/
def Step.writesOrEnds : Step → Bool
  | .access _ _ ev _ _ => ev.kind.writes
  | .alloc .. | .free .. | .erase .. | .persist .. | .quarantine .. | .revoke .. | .protect ..
    | .grant .. | .share .. | .crypto .. | .wrap .. | .endCtx _ | .preempt .. => true
  | _ => false

/-- A step `x` changes the state machine A's transient run `e` reads. -/
def probeTouchesA : CEv → CEv → Bool
  | .spec c _ _ cell _ _, .act c' (some r) .. => c' == c || Step.writesOrEnds r
  | .spec c _ _ cell _ _, .act c' none .. => c' == c
  | .spec c _ _ cell _ _, .env r => match r with
    | .recv c' _ => c' == c
    | .grant _ d _ _ => d == c
    | .share _ d _ => d == c
    | .fault .. | .writeBack _ | .access _ _ _ _ _ | .alloc .. | .crash => true
    | _ => false
  | .spec _ _ _ cell _ _, .spec _ _ _ cell' _ _ => cell == cell'
  | .spec c _ _ cell _ _, .glitch d .. => d == c
  | .spec _ _ _ cell _ _, .noise cell' _ => cell == cell'
  | _, _ => true

/-- The implementation machine of `(code, decl, hw)`: faults and glitches are error steps, transient runs
    probes taken inside a unit; visibility is `visibleTo` or `readsOthers` (a preempt always). -/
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
  equiv a b := a.ref = b.ref ∧ a.ctl = b.ctl ∧ a.uarch = b.uarch ∧ a.timeline.Perm b.timeline ∧
    (∀ (e' : Option CEv) (u : CSys), (∃ w, CStep code decl { hw with isolated := fun _ => false, wall := w } a e' u) →
      ∃ v, (∃ w, CStep code decl { hw with isolated := fun _ => false, wall := w } b e' v) ∧
        v.ref = u.ref ∧ v.ctl = u.ctl ∧ v.uarch = u.uarch ∧ v.timeline.Perm u.timeline) ∧
    (∀ (e' : Option CEv) (u : CSys), (∃ w, CStep code decl { hw with isolated := fun _ => false, wall := w } b e' u) →
      ∃ v, (∃ w, CStep code decl { hw with isolated := fun _ => false, wall := w } a e' v) ∧
        v.ref = u.ref ∧ v.ctl = u.ctl ∧ v.uarch = u.uarch ∧ v.timeline.Perm u.timeline)
  faultLoc e := match e with
    | some (.env (.fault l _), _) => some l
    | _ => none
  touches e a := match e with
    | some (.act _ (some r) .., _) => Step.touchesAt r a
    | some (.env r, _) => Step.touchesAt r a
    | some (.spec .., _) => true
    | _ => false
  probeTouches e x := match e, x with
    | some (pe, _), some (xe, _) => probeTouchesA pe xe
    | _, _ => true
  strikes e := match e with
    | some (.glitch c .., _) => some c
    | _ => none
  forces := fun e => match e with
    | some (.act _ (some (.preempt _ c')) .., _) => some c'
    | _ => none
  endsAll e := match e with
    | some (.env .crash, _) => true
    | _ => false

/-- The implementation machine of program `p` as the ideal construction reads it (`implOf`). -/
def impl (M : CodeModel) (p : String) (h : Hw) : IdealRun.Impl := implOf (M.code p) (M.decl p) h

end Gabbro.Core.Goal
