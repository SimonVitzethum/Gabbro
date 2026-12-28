module
public import Core.Trusted.Goal.Legs
public import Core.Trusted.Goal.LegsSteps
public import Core.Trusted.Platform.Start
public import Core.Trusted.Properties2
public import Core.Trusted.Reading
@[expose] public section
namespace Gabbro.Core.Goal
open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
/-- The code of program `p`: its elaboration, with declared devices placed by the trusted base. -/
def CodeModel.code (M : CodeModel) (p : String) : Code :=
  Gabbro.Core.LibAB.withDevices (M.elaborate p) (deviceBaseOfText p) (devicesOfText p)
/-- The declarations of program `p`, read from its text. -/
def CodeModel.decl (_ : CodeModel) (p : String) : Decl := Decl.ofText p
/-- The domain every context of program `p` starts in, read from its text. -/
def CodeModel.initDom (_ : CodeModel) (p : String) : Ctx → Domain := domainsOfText p
/-- `p`'s selected rows: exactly `rowsOfText`, nothing added (`declare constTime n` → row `32 * n + 6`; no
    `declare os` → contract `0`, generic, by omission). Which rows `GabbroGoal` forces accepted texts
    to select is PERFECT-MODEL §2.4; no deployment premise hides outside the text. -/
noncomputable def CodeModel.rowsOf (M : CodeModel) (p : String) : List Nat :=
  rowsOfText p
/-- The selected rows hold of `h`, its blind host matches the selected host contract, a clock reading carries the
    level the text declares for the domain it is made in, and comparisons are revealed as it declares. The pool is
    a part of the memory the image keeps for itself: no row and nothing to trust, but a fact of the image. `SRealises`
    discharges it, since it explains every run of the image under an `h` this predicate holds of; an end compiler owes
    the same. -/
def CodeModel.rowsHold (M : CodeModel) (p : String) (h : Hw) : Prop :=
  (∀ i ∈ M.rowsOf p, (catalogue i).holds h) ∧ h.PlatformOk ∧
    h.blindHost = ((S.osCatalogue (osOfText p)).map fun c => c.io.blind).getD false ∧
    h.domLevel = (M.decl p).level ∧ h.reveals = (M.decl p).reveal ∧ h.freeTold = false ∧
    h.pool = M.pool p
/-- A step of machine A running program `p` under hardware choice `h`. -/
def CodeModel.step (M : CodeModel) (p : String) (h : Hw) : CSys → Option CEv → CSys → Prop :=
  CStep (M.code p) (M.decl p) h
/-- The reference state program `p` starts in: its starting domains and the durable region its text declares. -/
def CodeModel.start (M : CodeModel) (p : String) : State := State.empty (M.initDom p) (durableOfText p)
/-- The start of program `p` on machine A. -/
def CodeModel.init (M : CodeModel) (p : String) : CSys := codeInit (M.code p) (M.initDom p) (durableOfText p)
/-- Every declared entry is usable: below the device base, distinct, at an instruction, a form start. -/
def CodeModel.EntryBound (M : CodeModel) (p : String) : Prop :=
  (∀ c l, (c, l) ∈ entriesOfText p → (M.decl p).device c = false →
    (M.code p).entry c = addrOfText p l ∧ addrOfText p l < deviceBaseOfText p ∧
      (M.code p).instr (addrOfText p l) ≠ none) ∧
  (∀ c₁ l₁ c₂ l₂, (c₁, l₁) ∈ entriesOfText p → (c₂, l₂) ∈ entriesOfText p → c₁ ≠ c₂ →
    addrOfText p l₁ ≠ addrOfText p l₂) ∧
  (∀ c, (M.decl p).device c = false → (M.code p).entry c < deviceBaseOfText p) ∧
  (∀ c, (M.decl p).device c = false → (∀ l, (headOfText p c, l) ∉ entriesOfText p) →
    (M.code p).entry c = addrOfText p (headerLen p)) ∧
  (∀ c, (M.decl p).device c = false → (M.code p).instr ((M.code p).entry c) ≠ none) ∧
  (∀ c l, (c, l) ∈ entriesOfText p → l ∈ M.srules.formStartLines p) ∧
  (∀ c₁ l₁ c₂ l₂, (c₁, l₁) ∈ entriesOfText p → (c₂, l₂) ∈ entriesOfText p → c₁ ≠ c₂ →
    ((S.formStarts M.srules.template 0 0 (M.srules.forms p)).find? fun f => f.1 == l₁).map Prod.snd ≠
    ((S.formStarts M.srules.template 0 0 (M.srules.forms p)).find? fun f => f.1 == l₂).map Prod.snd)
/-- The executions of B of program `p` under `h`, with its durable region, answers labelled as its text
    declares (payloads words, as in A's `OutsideStep`) and outside writes words. -/
def CodeModel.execsB (M : CodeModel) (p : String) (h : Hw) : Execution → Prop := fun x =>
  ExecutionOf (M.code p) h (M.decl p).outside (M.decl p).device (M.decl p).clearance (M.initDom p) x ∧
    x.durRegion = durableOfText p ∧
    (∀ i c m, x.event i = some (.recv c m) → m.label = labelOfText p m.qid ∧ m.payload < 2 ^ 64) ∧
    (h.freshRandom = true → ∀ i c m, x.event i = some (.recv c m) → (M.decl p).random m.qid ≠ [] →
      x.recvCount i c m.qid < x.askCount i c m.qid) ∧
    (∀ i h e a d, x.event i = some (.access h e a d) → (M.decl p).outside e.ctx = true → e.value < 2 ^ 64) ∧
    (∀ i l v, x.event i = some (.fault l v) → v < 2 ^ 64) ∧
    (∀ i c base size gen owner label kind purpose dur ly shp, x.event i = some (.alloc c base size gen owner label kind
      purpose dur ly shp) →
      (M.decl p).outside c = true → label = (M.decl p).clearance c ∧ owner = M.initDom p c) ∧
    (∀ i c base size gen owner label kind purpose dur ly shp content,
      x.event i = some (.allocFresh c base size gen owner label kind
      purpose dur ly shp content) →
      (M.decl p).outside c = true → label = (M.decl p).clearance c ∧ owner = M.initDom p c ∧ h.zeroesFresh = false) ∧
    (∀ i c d h a shp, x.event i = some (.grant c d h a shp) → (M.decl p).outside c = true →
      shp = (M.decl p).clearance c) ∧
    ∀ i c d h shp, x.event i = some (.share c d h shp) → (M.decl p).outside c = true →
      shp = (M.decl p).clearance c
/-- The runs of A of program `p` under hardware choice `h`, each read event by event as an execution. -/
def CodeModel.execsA (M : CodeModel) (p : String) (h : Hw) : Execution → Prop := fun x =>
  ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
    x = Execution.ofList (AB.readRun (M.start p) [] (emitted CEv.emit es)) (M.initDom p)
      (durableOfText p)
/-- Entry controls agree per context: same address, registers, labels, handles (as B handles),
    messages (without B index) and release marks; `taken`/`owed` stay each machine's own. -/
def CtlAgrees (ctl : Ctx → Ctl) (t0 : Ctx → TCtl) : Prop :=
  ∀ c, (ctl c).pc = (t0 c).pc ∧ (ctl c).reg = (t0 c).reg ∧ (ctl c).lab = (t0 c).lab ∧
    (ctl c).capLab = (t0 c).capLab ∧ (ctl c).msgLab = (t0 c).msgLab ∧ (ctl c).ctl = (t0 c).ctl ∧
    (∀ r, AB.toHandle ((ctl c).cap r) = (t0 c).cap r) ∧ (ctl c).rel = (t0 c).rel ∧
    ∀ m, ((ctl c).msg m).map AB.toMessage = ((t0 c).msg m).map Prod.snd
/-- `p`'s A runs from free start `⟨s, ctl, ua, []⟩` (`ua` free timing-cell state, as at cold start), read
    event-by-event as executions from `s` (free durable contents seed). Catalogue-conformant start:
    admissible state at declared domains/durable region, admissible entry controls. -/
def CodeModel.execsAFrom (M : CodeModel) (p : String) (h : Hw) (s : State) (ctl : Ctx → Ctl)
    (ua : Nat → Nat) : Execution → Prop := fun x =>
  AdmissibleStart s ∧ s.dom = M.initDom p ∧ s.durRegion = durableOfText p ∧
    AdmissibleCtl (M.code p) ctl ∧
  ∃ es u, ReachesBy (M.step p h) ⟨s, ctl, ua, []⟩ es u ∧
    x = Execution.ofList (AB.readRun s [] (emitted CEv.emit es)) (M.initDom p) (durableOfText p)
      s.durable ua
/-- The executions of B of program `p` from free entry controls `t0` and the start image
    (`img` durable contents, `ua0` timing-cell state): `ExecutionOfFrom` with its durable region
    and the `execsB` pinning clauses; admissible start controls, crash restart from a
    `RestartTCtlOk` control, first reads and the first crash image seeded from `img`. -/
def CodeModel.execsBFrom (M : CodeModel) (p : String) (h : Hw) (t0 : Ctx → TCtl)
    (img ua0 : Nat → Nat) : Execution → Prop := fun x =>
  ExecutionOfFrom (M.code p) h (M.decl p).outside (M.decl p).device (M.decl p).clearance
    (M.initDom p) t0 img ua0 x ∧
    x.durRegion = durableOfText p ∧ AdmissibleTCtl (M.code p) t0 ∧
    (∀ i c m, x.event i = some (.recv c m) → m.label = labelOfText p m.qid ∧ m.payload < 2 ^ 64) ∧
    (h.freshRandom = true → ∀ i c m, x.event i = some (.recv c m) → (M.decl p).random m.qid ≠ [] →
      x.recvCount i c m.qid < x.askCount i c m.qid) ∧
    (∀ i h e a d, x.event i = some (.access h e a d) → (M.decl p).outside e.ctx = true → e.value < 2 ^ 64) ∧
    (∀ i l v, x.event i = some (.fault l v) → v < 2 ^ 64) ∧
    (∀ i c base size gen owner label kind purpose dur ly shp, x.event i = some (.alloc c base size gen owner label kind
      purpose dur ly shp) →
      (M.decl p).outside c = true → label = (M.decl p).clearance c ∧ owner = M.initDom p c) ∧
    (∀ i c base size gen owner label kind purpose dur ly shp content,
      x.event i = some (.allocFresh c base size gen owner label kind
      purpose dur ly shp content) →
      (M.decl p).outside c = true → label = (M.decl p).clearance c ∧ owner = M.initDom p c ∧ h.zeroesFresh = false) ∧
    (∀ i c d h a shp, x.event i = some (.grant c d h a shp) → (M.decl p).outside c = true →
      shp = (M.decl p).clearance c) ∧
    ∀ i c d h shp, x.event i = some (.share c d h shp) → (M.decl p).outside c = true →
      shp = (M.decl p).clearance c
/-- What the two-run legs ask of the hardware where text `p` names the channel through the time of its operands open:
    that no operand moves a duration or a trace (row 5). A text that selects the row has it from there. -/
def timeKept (p : String) (h : Hw) : Prop := opensTiming p = true → (catalogue 5).holds h
/-- The set of executions `E h` of program `p` is noninterferent at observer level `ℓ` under the declared
    outside parties, clearances, releases and domain levels and the confinement of the hardware choice `h`. -/
def CodeModel.Secure (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) (E : Hw → Execution → Prop) : Prop :=
  NoninterferentAt (E h) (E h.simulated) h (M.decl p).outside h.confined (M.decl p).clearance
    (M.decl p).release (M.decl p).channelLevel (M.decl p).level
    h.isolated h.outsideTouches h.wall ℓ
/-- The run of A of program `p` along `tr`, read event by event as an execution seeded with the
    start state `s` (`s.durable` durable contents, `ua` timing-cell state), as in `execsAFrom`. -/
def CodeModel.readOfFrom (M : CodeModel) (p : String) (s : State) (ua : Nat → Nat)
    (tr : List (Option CEv × CSys)) : Execution :=
  Execution.ofList (AB.readRun s [] (emitted CEv.emit (tr.map Prod.fst))) (M.initDom p)
    (durableOfText p) s.durable ua
/-- The run of A of program `p` along `tr` from the model's empty start. -/
def CodeModel.readOf (M : CodeModel) (p : String) (tr : List (Option CEv × CSys)) : Execution :=
  M.readOfFrom p (M.start p) (M.init p).uarch tr
/-- A-NI at `ℓ`: every extension of the given trace matched by a secret-free extension of the secret-free
    trace (first direction); conversely a secret-free extension is answered by a given-trace extension, not
    itself necessarily secret-free — that direction asks no `SecretsZero` of the answer. -/
def CodeModel.SecureAFrom (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) (u0 : CSys) (s : State) : Prop :=
  ∀ tr, Trace (M.step p h) u0 tr → ∃ tr', Trace (M.step p h.simulated) u0 tr' ∧
    (M.readOfFrom p s u0.uarch tr').SecretsZero (M.decl p).outside (M.decl p).clearance ℓ ∧
    (M.readOfFrom p s u0.uarch tr').SameAllocatorChoices (M.readOfFrom p s u0.uarch tr) ∧
    (M.readOfFrom p s u0.uarch tr').lowInputs (M.decl p).outside (M.decl p).clearance h.wall h.isolated ℓ =
      (M.readOfFrom p s u0.uarch tr).lowInputs (M.decl p).outside (M.decl p).clearance h.wall h.isolated ℓ ∧
    noiseOf tr' = noiseOf tr ∧
    (M.readOfFrom p s u0.uarch tr').lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance
      (M.decl p).release (M.decl p).channelLevel (M.decl p).level h.isolated ℓ =
      (M.readOfFrom p s u0.uarch tr).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance
        (M.decl p).release (M.decl p).channelLevel (M.decl p).level h.isolated ℓ ∧
    sharedSeen h tr' = sharedSeen h tr ∧
    enabledChanges (M.code p) (M.decl p) h.simulated u0 ℓ tr' = enabledChanges (M.code p) (M.decl p) h u0 ℓ tr ∧
    (∀ z, Trace (M.step p h) u0 z → (∃ suf, tr ++ suf = z) → ∃ z', Trace (M.step p h.simulated) u0 z' ∧ (∃ suf',
      tr' ++ suf' = z') ∧
      (M.readOfFrom p s u0.uarch z').SecretsZero (M.decl p).outside (M.decl p).clearance ℓ ∧
      (M.readOfFrom p s u0.uarch z').SameAllocatorChoices (M.readOfFrom p s u0.uarch z) ∧
      (M.readOfFrom p s u0.uarch z').lowInputs (M.decl p).outside (M.decl p).clearance h.wall h.isolated ℓ =
        (M.readOfFrom p s u0.uarch z).lowInputs (M.decl p).outside (M.decl p).clearance h.wall h.isolated ℓ ∧
      noiseOf z' = noiseOf z ∧
      (M.readOfFrom p s u0.uarch z').lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance
        (M.decl p).release (M.decl p).channelLevel (M.decl p).level h.isolated ℓ =
      (M.readOfFrom p s u0.uarch z).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl
        p).release (M.decl p).channelLevel (M.decl p).level h.isolated ℓ ∧
      sharedSeen h z' = sharedSeen h z ∧ enabledChanges (M.code p) (M.decl p) h.simulated u0 ℓ z' = enabledChanges
        (M.code p) (M.decl p) h u0 ℓ z) ∧
    (∀ z', Trace (M.step p h.simulated) u0 z' → (∃ suf', tr' ++ suf' = z') →
      (M.readOfFrom p s u0.uarch z').toldBits = (M.readOfFrom p s u0.uarch tr').toldBits → ∃ z, Trace (M.step p h) u0 z
        ∧ (∃ suf, tr ++ suf = z) ∧ (M.readOfFrom p s u0.uarch z').SameAllocatorChoices (M.readOfFrom p s u0.uarch z) ∧
      (M.readOfFrom p s u0.uarch z').lowInputs (M.decl p).outside (M.decl p).clearance h.wall h.isolated ℓ =
        (M.readOfFrom p s u0.uarch z).lowInputs (M.decl p).outside (M.decl p).clearance h.wall h.isolated ℓ ∧
      noiseOf z' = noiseOf z ∧
      (M.readOfFrom p s u0.uarch z').lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance
        (M.decl p).release (M.decl p).channelLevel (M.decl p).level h.isolated ℓ =
      (M.readOfFrom p s u0.uarch z).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl
        p).release (M.decl p).channelLevel (M.decl p).level h.isolated ℓ ∧
      sharedSeen h z' = sharedSeen h z ∧ enabledChanges (M.code p) (M.decl p) h.simulated u0 ℓ z' = enabledChanges
        (M.code p) (M.decl p) h u0 ℓ z)
/-- Noninterference over A at `ℓ` from the model's empty start: `SecureAFrom` at `M.init p`. -/
def CodeModel.SecureA (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) : Prop :=
  M.SecureAFrom p h ℓ (M.init p) (M.start p)
/-- What the observer at `ℓ` sees of an A run: timed observations, shared timing cells, enabled changes, inputs. -/
noncomputable def CodeModel.lowObsFrom (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) (u0 : CSys)
    (s : State) (tr : List Choice) :
    List (Obs × Nat) × List ((Nat → Option Nat) × Nat) × List ((Ctx → Prop) × Nat) × List (Input × Nat) :=
  ((M.readOfFrom p s u0.uarch tr).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance
    (M.decl p).release (M.decl p).channelLevel (M.decl p).level h.isolated ℓ,
    sharedSeen h tr, enabledChanges (M.code p) (M.decl p) h u0 ℓ tr,
    (M.readOfFrom p s u0.uarch tr).lowInputs (M.decl p).outside (M.decl p).clearance h.wall h.isolated ℓ)
/-- What the observer at `ℓ` sees of an A run from the model's empty start. -/
noncomputable def CodeModel.lowObs (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) (tr : List Choice) :
    List (Obs × Nat) × List ((Nat → Option Nat) × Nat) × List ((Ctx → Prop) × Nat) × List (Input × Nat) :=
  M.lowObsFrom p h ℓ (M.init p) (M.start p) tr
/-- What the observer at `ℓ` sees of a B chain: timed observations, shared timing cells, enabled changes, inputs. -/
noncomputable def CodeModel.lowObsBFrom (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat)
    (E : Execution → Prop) (hs : List Execution) :
    List (Obs × Nat) × List ((Nat → Option Nat) × Nat) × List ((Ctx → Prop) × Nat) × List (Input × Nat) :=
  ((lastExec (M.initDom p) hs).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance
    (M.decl p).release (M.decl p).channelLevel (M.decl p).level h.isolated ℓ,
    (lastExec (M.initDom p) hs).sharedSeen h.outsideTouches h.wall, enabledChangesB
    E (M.decl p) h.wall h.isolated ℓ (M.initDom p) hs, (lastExec (M.initDom p) hs).lowInputs (M.decl
    p).outside (M.decl p).clearance h.wall h.isolated ℓ)
/-- What the observer at `ℓ` sees of a B chain from the model's empty start. -/
noncomputable def CodeModel.lowObsB (M : CodeModel) (p : String) (h : Hw) (ℓ : Nat) (hs : List Execution) :
    List (Obs × Nat) × List ((Nat → Option Nat) × Nat) × List ((Ctx → Prop) × Nat) × List (Input × Nat) :=
  M.lowObsBFrom p h ℓ (M.execsB p h) hs
/-- Declared device contexts: a device acts as its class program until its bus side takes over (`busSide`). -/
def deviceCtx (p : String) (c : Ctx) : Bool := (devicesOfText p).any fun dv => dv.2.1 == c
/-- The guarantees of the A run taking `es`. -/
def CodeModel.AGuarantees (M : CodeModel) (p : String) (hw : Hw) (es : List (Option CEv)) : Prop :=
  RunGuarantees (M.decl p) (M.start p) (emitted CEv.emit es) hw ∧
    RunGuaranteesExtra (M.start p) (emitted CEv.emit es) ∧
    ReleasesDeclared (M.decl p) (M.start p) (emitted CEv.emit es) ∧
    ProtocolsKept (M.decl p).protocol (emitted CEv.emit es) ∧
    ReachKept { M.decl p with outside := fun c => (M.decl p).outside c || deviceCtx p c } (M.start p)
      (emitted CEv.emit es) ∧
    CrashScoped (durableOfText p) (M.decl p).outside (M.start p) (emitted CEv.emit es) ∧
    SwitchesDeclared (M.decl p) (M.start p) (emitted CEv.emit es) ∧
    RegistersKept (deviceCtx p) (M.decl p).outside (M.start p) (emitted CEv.emit es)
/-- The declarations as a free start with the durable contents `img` reads them: the recovery invariant is owed only
    where the start satisfies it. No real start is lost: the first start has zero contents, from which the canonical
    legs demand the invariant unconditionally, and every later start stands on a crash image of an earlier run. -/
def _root_.Gabbro.Core.Ref.Decl.recoverFrom (d : Decl) (img : Nat → Nat) : Decl :=
  { d with recover := fun w => !d.recover img || d.recover w }
/-- The guarantees of the A run taking `es` from a free start `s`, the recovery invariant from starts satisfying it. -/
def CodeModel.AGuaranteesFrom (M : CodeModel) (p : String) (hw : Hw) (s : State) (es : List (Option CEv)) : Prop :=
  RunGuarantees ((M.decl p).recoverFrom s.durable) s (emitted CEv.emit es) hw ∧
    RunGuaranteesExtra s (emitted CEv.emit es) ∧
    ReleasesDeclared (M.decl p) s (emitted CEv.emit es) ∧
    ProtocolsKept (M.decl p).protocol (emitted CEv.emit es) ∧
    ReachKept { M.decl p with outside := fun c => (M.decl p).outside c || deviceCtx p c } s
      (emitted CEv.emit es) ∧
    CrashScoped (durableOfText p) (M.decl p).outside s (emitted CEv.emit es) ∧
    SwitchesDeclared (M.decl p) s (emitted CEv.emit es) ∧
    RegistersKept (deviceCtx p) (M.decl p).outside s (emitted CEv.emit es)
/-- The guarantees of the B execution `x` of program `p`, with the recovery invariant of the declarations `d`. -/
def CodeModel.BGuaranteesOf (M : CodeModel) (p : String) (d : Decl) (hw : Hw) (x : Execution) : Prop :=
  Consistent x (M.decl p).channelLevel (M.decl p).constDuration (M.decl p).budget d.recover (M.decl p).outside
    hw.persistAtomic8 ∧ MemoryWithin x (M.decl
    p).memLimit ∧
    StoresWithinLabel x ∧ ClausesKept x ∧ OutsideCleared x hw (M.decl p).outside
      (M.decl p).clearance (M.decl p).device (M.decl p).level ∧
    SharesConfined x ∧ HoldWithin x (M.decl p).holdLimit ∧ x.ReleasesDeclared (M.decl p).release (M.decl p).reveal ∧
      Typed x ∧
    x.ProtocolsKept (M.decl p).protocol ∧ x.ReachKept (M.decl p).reach (fun c => (M.decl p).outside c || deviceCtx p c)
      (M.decl p).channel (M.decl p).random ∧ AskOnce x ∧ SpawnsConfined x (M.decl p).device ∧
    LockRanked x ∧ ErasesOrdered x ∧ CrashScoped x (M.decl p).outside (durableOfText p) ∧
    x.SwitchesDeclared (M.decl p).switches ∧ FaithfulB x ∧ JoinEnded x ∧ LockFifo x ∧
    PreemptSilent x (M.decl p).outside ∧ RegistersKept x (deviceCtx p) (M.decl p).outside
/-- The guarantees of the B execution `x` of program `p` from the empty start. -/
def CodeModel.BGuarantees (M : CodeModel) (p : String) (hw : Hw) (x : Execution) : Prop :=
  M.BGuaranteesOf p (M.decl p) hw x
/-- The legs of A for program `p` along the events `es`, one by one. -/
def CodeModel.AList (M : CodeModel) (p : String) (hw : Hw) (es : List (Option CEv)) : List Prop :=
  let i := M.start p
  let r := emitted CEv.emit es
  let d := M.decl p
  [MemorySafe i r, ToctouFree i r, LeakFree i r, Gabbro.Core.Ref.NoDownFlow d.channelLevel i r, CryptoHygienic i r,
   Gabbro.Core.Ref.Erasure d.outside i r, Confinement i r, Gabbro.Core.Ref.LockDiscipline i r,
   Gabbro.Core.Ref.AskProvenance i r, Gabbro.Core.Ref.ConstTime d.constDuration i r,
   Gabbro.Core.Ref.RaceFree i r, Gabbro.Core.Ref.BudgetsMet d.budget i r, Gabbro.Core.Ref.Required i r,
   Gabbro.Core.Ref.CrashConsistent d i r hw.persistAtomic8, CrashImages d i r hw.persistAtomic8,
   ClausesHold i r, BoundsMet d i r, hw.dmaCoherent = true → Faithful i r,
   Gabbro.Core.Ref.OutsideCleared d hw i r, DisjointRun i r, LockExclusiveRun r, TypedRun i r, AskOnceRun i r,
   SpawnOnceRun i r, StoresWithinLabelRun i r, SharesConfinedRun i r, ReadsFromRealRun i r,
   ReleasesDeclared d i r, Gabbro.Core.Axiomatic.ProtocolsKept d.protocol r, Gabbro.Core.Ref.ReachKept { d with
     outside := fun c => d.outside c || deviceCtx p c } i r,
   Gabbro.Core.Ref.CrashScoped (durableOfText p) d.outside i r, Gabbro.Core.Ref.SwitchesDeclared d i r,
   Gabbro.Core.Ref.RegistersKept (deviceCtx p) d.outside i r]
/-- Legs of A holding by construction: `9, 17, 19, 20, 26` (newest-answer is not among them). -/
def aBuiltIn : List Nat := [9, 17, 19, 20, 26]
/-- Legs of B holding by `ExecutionOfFrom`: `0, 3, 10, 17, 18, 35, 36, 37, 38` (35 `FaithfulB`,
    36 `JoinEnded`, 37 `LockFifo`, 38 `PreemptSilent`, from its runtime and its clauses). -/
def bBuiltIn : List Nat := [0, 3, 10, 17, 18, 35, 36, 37, 38]
/-- The legs of B for program `p` on the execution `x`, one by one. -/
def CodeModel.BList (M : CodeModel) (p : String) (hw : Hw) (x : Execution) : List Prop :=
  let d := M.decl p
  GuaranteeList x d.channelLevel d.constDuration d.budget d.recover d.outside hw.persistAtomic8 ++
  [MemoryWithin x d.memLimit, StoresWithinLabel x, ClausesKept x,
    Gabbro.Core.Axiomatic.OutsideCleared x hw d.outside d.clearance d.device d.level, SharesConfined x,
    HoldWithin x d.holdLimit, x.ReleasesDeclared d.release d.reveal, Typed x, x.ProtocolsKept d.protocol,
    x.ReachKept d.reach (fun c => d.outside c || deviceCtx p c) d.channel d.random, AskOnce x,
    SpawnsConfined x d.device, LockRanked x, ErasesOrdered x,
    Gabbro.Core.Axiomatic.CrashScoped x d.outside (durableOfText p), x.SwitchesDeclared d.switches,
    FaithfulB x, JoinEnded x, LockFifo x, PreemptSilent x d.outside,
    Gabbro.Core.Axiomatic.RegistersKept x (deviceCtx p) d.outside]
/-- Progress on an infinite run within the fault envelope, with finitely many faults and crashes. -/
def CodeModel.Progresses (M : CodeModel) (p : String) (state : Nat → CSys) (label : Nat → Option CEv) :
    Prop :=
  (∀ n, WithinEnvelope (M.decl p) ((List.range n).map label)) →
  (∃ N, ∀ m, N ≤ m → (∀ l v, label m ≠ some (.env (.fault l v))) ∧
    (∀ c pc r v cap, label m ≠ some (.glitch c pc r v cap)) ∧
    (∀ c pc r v cap npc, label m ≠ some (.glitchPc c pc r v cap npc)) ∧
    label m ≠ some (.env .crash) ∧ label m ≠ some (.env .crashWarm)) →
  ∀ n c, (state n).ref.started c = true → (M.decl p).outside c = false → deviceCtx p c = false →
    (state n).ref.ended c = false → ∃ m, n ≤ m ∧ (AdvancesAt (M.code p) (deviceCtx p) (M.decl p).outside state label m c
      ∨
      (state m).ref.ended c = true ∨ ∃ t, n ≤ t ∧ t ≤ m ∧
        (label t = some (.env .crash) ∨ label t = some (.env .crashWarm)))
/-- Ends on an infinite run within the fault envelope: where no step from `N` on is a fault, a glitch or a crash, a
    started context that is no outside party and not declared endless ends, or waits for the outside at each step from
    some one on. A cycle of looks among contexts is no such wait. -/
def CodeModel.Finishes (M : CodeModel) (p : String) (state : Nat → CSys) (label : Nat → Option CEv) : Prop :=
  (∀ n, WithinEnvelope (M.decl p) ((List.range n).map label)) →
  ∀ N, (∀ m, N ≤ m → (∀ l v, label m ≠ some (.env (.fault l v))) ∧
    (∀ c pc r v cap, label m ≠ some (.glitch c pc r v cap)) ∧
    (∀ c pc r v cap npc, label m ≠ some (.glitchPc c pc r v cap npc)) ∧
    label m ≠ some (.env .crash) ∧ label m ≠ some (.env .crashWarm)) →
  ∀ n c, N ≤ n → (state n).ref.started c = true → (M.decl p).outside c = false → deviceCtx p c = false →
    (M.decl p).endless c = false →
    ∃ m, n ≤ m ∧ ((state m).ref.ended c = true ∨ ∀ l, m ≤ l → Waiting (M.code p) (deviceCtx p) (state l) c)
/-- Every started, unended non-device context reached within the fault envelope waits or synchronises, crash- and
    fault-free. -/
def CodeModel.ContinuesFrom (M : CodeModel) (p : String) (h : Hw) (u0 : CSys) : Prop :=
  ∀ es u c, ReachesBy (M.step p h) u0 es u → WithinEnvelope (M.decl p) es → u.ref.started c = true →
    (M.decl p).outside c = false → deviceCtx p c = false → u.ref.ended c = false →
    Waiting (M.code p) (deviceCtx p) u c ∨ ∃ es' u' r v d cell w rd t,
      ReachesBy (M.step p h) u es' u' ∧ some (.env .crash) ∉ es' ∧
        some (.env .crashWarm) ∉ es' ∧ (∀ l v, some (.env (.fault l v)) ∉ es') ∧
      (∀ c' pc r' v' cap, some (.glitch c' pc r' v' cap) ∉ es') ∧
      (∀ c' pc r' v' cap npc, some (.glitchPc c' pc r' v' cap npc) ∉ es') ∧
      M.step p h u' (some (.act c (some r) v d cell w rd)) t
        ∧
      r.synchronizes (fun d => (M.decl p).outside d && !deviceCtx p d) = true ∧ r.givesFresh u'.ref
/-- Every reached, started, unended non-device context of the empty start waits or synchronises. -/
def CodeModel.Continues (M : CodeModel) (p : String) (h : Hw) : Prop :=
  M.ContinuesFrom p h (M.init p)
/-- The machine of `(code, decl, hw)` as the refinement reads it. A restore puts every context back where the snapshot
    left it, so it ends them all, as a crash does. -/
def implOf (code : Code) (decl : Decl) (hw : Hw) : IdealRun.Impl where
  State := CSys
  Label := CEv × Bool
  step u e v := ∃ e', CStep code decl hw u e' v ∧ e = e'.map fun x => (x, readsOthers code u x)
  actor e := match e with
    | some (.act c .., _) => some c
    | _ => none
  visible e := match e with
    | some (.act _ (some (.preempt ..)) .., _) => true
    | some (.act _ _ v _ _ _ _, b) => v || b
    | some (.env (.fault ..), _) => false
    | some (.env _, _) | some (.noise .., _) | some (.clockJump .., _) => true
    | _ => false
  ends e c := match e with
    | some (.env .crash, _) | some (.env .crashWarm, _) | some (.restore _, _) => true
    | some (.act _ (some (.preempt _ c' _)) .., _) | some (.env (.preempt _ c' _), _)
      | some (.env (.resetDev c'), _) => c' == c
    | _ => false
  touches u e a := match e with
    | some (.act _ (some r) .., _) | some (.env r, _) => Step.touchesAt u.ref r a
    | _ => false
/-- The implementation machine of program `p` as the refinement reads it (`implOf`). -/
def impl (M : CodeModel) (p : String) (h : Hw) : IdealRun.Impl := implOf (M.code p) (M.decl p) h
/-- The refinement of A from `u0` (`IdealRun.RefinesIdeal`), of the runs within the declared fault envelope: past it a
    masked address is wrong, and a context reaches the private cells of another with nothing visible between. -/
def CodeModel.RefinesA (M : CodeModel) (p : String) (h : Hw) (u0 : CSys) : Prop :=
  ∀ tr t, IdealRun.Path (impl M p h) u0 tr t →
    WithinEnvelope (M.decl p) (tr.map fun x => x.2.map Prod.fst) → IdealRun.WholeUnits (impl M p h) tr
end Gabbro.Core.Goal
