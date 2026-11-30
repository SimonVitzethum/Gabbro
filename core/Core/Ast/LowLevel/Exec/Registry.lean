module

public import Core.Ast.LowLevel.Exec.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Waechter Katalog Maschine

/-- Declaring a state appends it; the first declaration starts the core in
    the arrival state. -/
def StateDeclMeaningAussage : Prop :=
  ∀ decl s c frame, (ExecInstruction.declareState decl).evaluate s c = some frame →
    frame.states = (s.lokal c).states ++ [decl] ∧
    frame.result = some (.stateDeclared (s.lokal c).states.length) ∧
    frame.current = match (s.lokal c).states with | [] => some 0 | _ => (s.lokal c).current

/-- A same-state jump keeps the current state and records both slots. -/
def JumpMeaningAussage : Prop :=
  ∀ code state s c frame, (ExecInstruction.jump code state).evaluate s c = some frame →
    (s.lokal c).current = some state ∧ state < (s.lokal c).states.length ∧
    ¬ (s.lokal c).halted ∧ frame.current = some state ∧
    frame.result = some (.jumped code state)

/-- A long transfer changes the current state abstractly: the destination
    differs, exists, and carries a space exactly when translation is on. -/
def JumpLongMeaningAussage : Prop :=
  ∀ code dest sp st s c frame,
    (ExecInstruction.jumpLong code dest sp st).evaluate s c = some frame →
    ∃ cur decl, (s.lokal c).current = some cur ∧ cur ≠ dest ∧
      (s.lokal c).states[dest]? = some decl ∧ ¬ (s.lokal c).halted ∧
      frame.current = some dest ∧ frame.activeSpace = sp ∧
      frame.result = some (.jumpedLong code dest) ∧
      (decl.translation = .on → ∃ id, sp = some id) ∧
      (decl.translation = .off → sp = none)

/-- Waiting and stopping need a started, running core. -/
def WaitMeaningAussage : Prop :=
  ∀ s c frame, ExecInstruction.waitInterrupt.evaluate s c = some frame →
    (s.lokal c).current.isSome ∧ ¬ (s.lokal c).halted ∧
    frame.result = some .waited ∧ frame.halted = false

def StopMeaningAussage : Prop :=
  ∀ s c frame, ExecInstruction.stopCore.evaluate s c = some frame →
    (s.lokal c).current.isSome ∧ ¬ (s.lokal c).halted ∧
    frame.result = some .stopped ∧ frame.halted = true

/-- An entry installs a fresh vector name; privileged kinds need the own
    stack, and only interrupts carry a priority. -/
def EntryMeaningAussage : Prop :=
  ∀ name kind stack priority s c frame,
    (ExecInstruction.declareEntry name kind stack priority).evaluate s c = some frame →
    (s.lokal c).entries.all (fun p => p.1.val != name.val) ∧
    (kind.needsOwnStack → stack = .own) ∧
    (kind.needsPriority ↔ priority.isSome) ∧
    frame.entries = (s.lokal c).entries ++ [(name, kind)] ∧
    frame.result = some (.entryDeclared name)

def JumpJointAussage : Prop :=
  ExecErfuellbarNach .jump fun «prefix» op =>
    ∃ decl code state, «prefix» = [.declareState decl] ∧ op = .jump code state

def JumpLongJointAussage : Prop :=
  ExecErfuellbarNach .jumpLong fun «prefix» op =>
    ∃ first second code dest sp st, «prefix» = [.declareState first, .declareState second] ∧
      op = .jumpLong code dest sp st

def WaitJointAussage : Prop :=
  ExecErfuellbarNach .waitInterrupt fun «prefix» op =>
    ∃ decl, «prefix» = [.declareState decl] ∧ op = .waitInterrupt

def StopJointAussage : Prop :=
  ExecErfuellbarNach .stopCore fun «prefix» op =>
    ∃ decl, «prefix» = [.declareState decl] ∧ op = .stopCore

/-- A capability read reports a boolean slot value. A guaranteed feature is
    reported true, an excluded one false; an open one admits both, and the step
    chooses. All current target rows are open, so the row permits either value. -/
def CapsMeaningAussage : Prop :=
  ∀ dest feature handler s c frame,
    (ExecInstruction.readCaps dest feature handler).evaluate s c = some frame →
    (s.lokal c).current.isSome ∧ ¬ (s.lokal c).halted ∧
    (frame.result = some (.capsElse handler) ∨
      (∃ v, frame.werte dest = some v ∧
        (feature = none → v = 1) ∧
        (∀ f, feature = some f → (v = 0 ∨ v = 1) ∧
          ∀ k : Katalog, k.plattform.ziel.featureErlaubt f v) ∧
        frame.result = some (.capsRead dest feature)))

/-- The machine state carries no per-core cycle counter, so a cycle read only
    reports an outside value into a bound slot; it claims no monotonicity. -/
def CyclesMeaningAussage : Prop :=
  ∀ dest s c frame, (ExecInstruction.readCycles dest).evaluate s c = some frame →
    (s.lokal c).current.isSome ∧ ¬ (s.lokal c).halted ∧
    (∃ v, frame.werte dest = some v) ∧
    frame.result = some (.cyclesRead dest)

def CapsJointAussage : Prop :=
  (ExecErfuellbarNach .cpuCaps fun «prefix» op =>
    ∃ decl, «prefix» = [.declareState decl] ∧ op = .readCaps 0 (some 0) 0) ∧
  (ExecErfuellbarNach .cpuCaps fun «prefix» op =>
    ∃ decl, «prefix» = [.declareState decl] ∧ op = .readCaps 1 (some 0) 0)

def CyclesJointAussage : Prop :=
  ExecErfuellbarNach .cpuCycles fun «prefix» op =>
    ∃ decl, «prefix» = [.declareState decl] ∧ op = .readCycles 0

/-- One `measure` step grows the log by exactly one entry: the two run-time slots name the digest
     the row reports and the measurement register it is recorded in. Earlier entries stay unchanged. -/
def MeasureMeaningAussage : Prop :=
  ∀ digestSlot regSlot s c frame,
    (ExecInstruction.measure digestSlot regSlot).evaluate s c = some frame →
    ∃ digest register, (s.lokal c).werte digestSlot = some digest ∧
      (s.lokal c).werte regSlot = some register ∧
      frame.attestation.measurements =
        (s.lokal c).attestation.measurements.extend ⟨register, digest⟩ ∧
      frame.result = some (.measured ⟨register, digest⟩) ∧
      frame.attestation.row = (s.lokal c).attestation.row

/-- Every quote produced by `attest` names exactly the entries extended so far, under the selected
     row's hardware key, together with the caller's nonce. This is the model-side precursor of
     `gabbro_attested`: the quote carries no measurement the log does not already carry. -/
def AttestReflectsAussage : Prop :=
  ∀ nonceSlot destSlot failure s c frame,
    (ExecInstruction.attest nonceSlot destSlot failure).evaluate s c = some frame →
    ∀ quote, frame.result = some (.attested quote) →
    ∃ nonce row, (s.lokal c).werte nonceSlot = some nonce ∧
      (s.lokal c).attestation.row = some row ∧
      attestationRowWellFormedStatement row ∧
      quote.nonce = nonce ∧ quote.keyClass = row.keyClass ∧
      quote.registers = (s.lokal c).attestation.measurements.entries ∧
      frame.attestation.quote = some quote ∧ frame.werte destSlot = some 1

/-- When the selected row is not admitted, `attest` takes the else channel and changes no
     measurement state: neither the log nor the last quote is replaced. -/
def AttestElseAussage : Prop :=
  ∀ nonceSlot destSlot failure s c frame,
    (ExecInstruction.attest nonceSlot destSlot failure).evaluate s c = some frame →
    frame.result = some (.attestFailed failure) →
    frame.attestation.measurements = (s.lokal c).attestation.measurements ∧
    frame.attestation.quote = (s.lokal c).attestation.quote

/-- The prefix shared by the non-degeneracy instances: a declared state, two measurement slots,
     two `measure` steps, the selected catalogue row and a nonce slot. -/
def attMeasurePrefix (decl : ExecStateDecl) (row : AttestationRow) : List ExecInstruction :=
  [.declareState decl, .readCaps 0 none 0, .readCycles 1, .measure 0 1,
    .measure 0 1, .setAttestationRow row, .readCaps 2 none 0]

def MeasureJointAussage : Prop :=
  ExecErfuellbarNach .measure fun «prefix» op =>
    ∃ decl row, «prefix» = attMeasurePrefix decl row ∧ op = .measure 0 1

def AttestJointAussage : Prop :=
  ExecErfuellbarNach .attest fun «prefix» op =>
    ∃ decl row, «prefix» = attMeasurePrefix decl row ∧
      attestationRowWellFormedStatement row ∧ op = .attest 2 3 4

def AttestElseJointAussage : Prop :=
  ExecErfuellbarNach .attest fun «prefix» op =>
    ∃ decl row, «prefix» = attMeasurePrefix decl row ∧
      ¬ attestationRowWellFormedStatement row ∧ op = .attest 2 3 4

/-- Non-degeneracy of the two forms together: a reachable run with two measurements followed by one
     quote, and a reachable run whose unadmitted row takes the `else` channel. -/
def MeasureAttestJointAussage : Prop := AttestJointAussage ∧ AttestElseJointAussage

def SuspendSystemMeaningAussage : Prop :=
  ∀ resume arguments failure s c frame,
    (ExecInstruction.suspendSystem resume arguments failure).evaluate s c = some frame →
    (s.lokal c).current.isSome ∧ ¬ (s.lokal c).halted ∧ ¬ (s.lokal c).suspended ∧
    ((s.lokal c).serviceAntwort = false →
      frame.result = some (.systemSuspendElse failure) ∧
      frame.suspended = false ∧ frame.generation = (s.lokal c).generation) ∧
    ((s.lokal c).serviceAntwort = true →
      frame.result = some (.systemSuspended resume failure) ∧
      frame.suspended = true ∧ frame.generation = (s.lokal c).generation) ∧
    frame.states = (s.lokal c).states ∧
    ∀ a, a ∈ arguments → frame.werte a = (s.lokal c).werte a

/-- A per-core deep idle suspend always parks the core and never takes a terminal halt. -/
def SuspendCoreMeaningAussage : Prop :=
  ∀ resume s c frame,
    (ExecInstruction.suspendCore resume).evaluate s c = some frame →
    (s.lokal c).current.isSome ∧ ¬ (s.lokal c).halted ∧ ¬ (s.lokal c).suspended ∧
    frame.result = some (.coreSuspended resume) ∧ frame.suspended = true ∧
    frame.states = (s.lokal c).states

/-- The resume arrival comes up in the declared state with a fresh volatile frame, an advanced
     generation and no value carried over from before the suspend. -/
def ResumeMeaningAussage : Prop :=
  ∀ state s c frame,
    (ExecInstruction.resumeArrival state).evaluate s c = some frame →
    state < (s.lokal c).states.length ∧
    frame.current = some state ∧ frame.pc = 0 ∧
    frame.generation = (s.lokal c).generation.succ ∧
    frame.resumeSlot = some state ∧
    (∀ i, frame.werte i = none) ∧
    frame.result = some (.resumed state frame.generation) ∧
    frame.halted = false ∧ frame.suspended = false ∧
    frame.states = (s.lokal c).states ∧
    frame.microcodeRows = (s.lokal c).microcodeRows ∧
    frame.activeRevision = (s.lokal c).activeRevision

/-- The frame-level arrival is the entry frame of the machine's existing restart machinery: durable
     bytes survive, volatile state is discarded, the global ledgers stay and the epoch advances. -/
def ResumeWiederanlaufAussage : Prop :=
  ∀ (s : ExecState) (arrival : ExecFrame) (core t : Nat),
    (execResumeState s arrival core t).lokal entryContext = arrival.verwerfen ∧
    (execResumeState s arrival core t).epoche = t + 1 ∧
    (execResumeState s arrival core t).status entryContext = .laeuft ∧
    (execResumeState s arrival core t).persistenz.dauerhaft = s.persistenz.dauerhaft ∧
    (execResumeState s arrival core t).verbraucht = s.verbraucht

/-- A blob whose revision has a platform row activates exactly that revision; a blob without a row
     takes the else channel. Neither case stops the machine. -/
def MicrocodeMeaningAussage : Prop :=
  ∀ blob failure s c frame,
    (ExecInstruction.updateMicrocode blob failure).evaluate s c = some frame →
    (s.lokal c).current.isSome ∧ ¬ (s.lokal c).halted ∧
    (match microcodeRowOf (s.lokal c) blob with
      | some row =>
          frame.activeRevision = some row.revision ∧
          frame.result = some (.microcodeUpdated row.revision) ∧
          frame.microcodeRows = (s.lokal c).microcodeRows
      | none =>
          frame.result = some (.microcodeElse failure) ∧
          frame.activeRevision = (s.lokal c).activeRevision)

/-- A further core starts at its platform arrival frame: its frame is the boot frame of a state
     that assigns that core, at the first instruction, with the context running. -/
def CoreArrivalAussage : Prop :=
  ∀ (regions : List Strecke) (core : Nat),
    let d := execBoot regions (some core)
    ((d.lokal entryContext).pc = 0 ∧ (d.kerne core).laeuft = some entryContext ∧
      d.status entryContext = .laeuft)

/-- A start with a withheld service answer takes the else channel and changes nothing the caller
     owns; an accepted start records the core and target and keeps the caller running. -/
def StartCoreMeaningAussage : Prop :=
  ∀ core target args stack failure s c frame,
    (ExecInstruction.startCore core target args stack failure).evaluate s c = some frame →
    (s.lokal c).current.isSome ∧ ¬ (s.lokal c).halted ∧
    ((s.lokal c).serviceAntwort = false →
      frame.result = some (.coreStartElse failure) ∧
      frame.activeSpace = (s.lokal c).activeSpace ∧
      frame.stapel = (s.lokal c).stapel) ∧
    ((s.lokal c).serviceAntwort = true →
      frame.result = some (.coreStarted core target) ∧
      frame.stapel = (s.lokal c).stapel) ∧
    frame.states = (s.lokal c).states

/-- Non-degeneracy: a suspend form and its else channel both have an instance in which the source
     elaborates and the instruction evaluates. The witness is a frame, not a compiler run. -/
def SuspendSystemJointAussage : Prop :=
  (∃ (scope : ExecScope) (tree : ExecTree .suspendSystem) (op : ExecInstruction)
      (s : ExecState) (c : Kontext) (frame : ExecFrame),
    elaborateExec scope tree = some op ∧ op.evaluate s c = some frame ∧
      frame.result = some (.systemSuspended 0 1) ∧ frame.suspended = true) ∧
  (∃ (scope : ExecScope) (tree : ExecTree .suspendSystem) (op : ExecInstruction)
      (s : ExecState) (c : Kontext) (frame : ExecFrame),
    elaborateExec scope tree = some op ∧ op.evaluate s c = some frame ∧
      frame.result = some (.systemSuspendElse 1) ∧ frame.suspended = false)

def SuspendCoreJointAussage : Prop :=
  ∃ (scope : ExecScope) (tree : ExecTree .suspendCore) (op : ExecInstruction)
      (s : ExecState) (c : Kontext) (frame : ExecFrame),
    elaborateExec scope tree = some op ∧ op.evaluate s c = some frame ∧
      frame.result = some (.coreSuspended 0) ∧ frame.suspended = true

def ResumeJointAussage : Prop :=
  ∃ (scope : ExecScope) (tree : ExecTree .resumeArrival) (op : ExecInstruction)
      (s : ExecState) (c : Kontext) (frame : ExecFrame),
    elaborateExec scope tree = some op ∧ op.evaluate s c = some frame ∧
    (∃ state, frame.result = some (.resumed state frame.generation) ∧
      frame.current = some state ∧ frame.werte = fun _ => none)

def MicrocodeJointAussage : Prop :=
  (∃ (scope : ExecScope) (tree : ExecTree .cpuUpdateMicrocode) (op : ExecInstruction)
      (s : ExecState) (c : Kontext) (frame : ExecFrame),
    elaborateExec scope tree = some op ∧ op.evaluate s c = some frame ∧
      (∃ revision, frame.result = some (.microcodeUpdated revision) ∧
        frame.activeRevision = some revision)) ∧
  (∃ (scope : ExecScope) (tree : ExecTree .cpuUpdateMicrocode) (op : ExecInstruction)
      (s : ExecState) (c : Kontext) (frame : ExecFrame),
    elaborateExec scope tree = some op ∧ op.evaluate s c = some frame ∧
      frame.result = some (.microcodeElse 1))

def StartCoreJointAussage : Prop :=
  (∃ (scope : ExecScope) (tree : ExecTree .startCore) (op : ExecInstruction)
      (s : ExecState) (c : Kontext) (frame : ExecFrame),
    elaborateExec scope tree = some op ∧ op.evaluate s c = some frame ∧
      frame.result = some (.coreStarted 0 0)) ∧
  (∃ (scope : ExecScope) (tree : ExecTree .startCore) (op : ExecInstruction)
      (s : ExecState) (c : Kontext) (frame : ExecFrame),
    elaborateExec scope tree = some op ∧ op.evaluate s c = some frame ∧
      frame.result = some (.coreStartElse 1))

def SuspendSystemAussage : Prop :=
  execObligationsKern .suspendSystem ∧ SuspendSystemMeaningAussage ∧ SuspendSystemJointAussage

def SuspendCoreAussage : Prop :=
  execObligationsKern .suspendCore ∧ SuspendCoreMeaningAussage ∧ SuspendCoreJointAussage

def ResumeArrivalAussage : Prop :=
  execObligationsKern .resumeArrival ∧ ResumeMeaningAussage ∧
    ResumeWiederanlaufAussage ∧ ResumeJointAussage

def CpuUpdateMicrocodeAussage : Prop :=
  execObligationsKern .cpuUpdateMicrocode ∧ MicrocodeMeaningAussage ∧
    MicrocodeHardwareAussage ∧ MicrocodeJointAussage

def StartCoreAussage : Prop :=
  execObligationsKern .startCore ∧ StartCoreMeaningAussage ∧ CoreArrivalAussage ∧
    StartCoreJointAussage

def MeaningAussageExec : ExecForm → Prop
  | .stateDecl => StateDeclMeaningAussage
  | .jump => JumpMeaningAussage
  | .jumpLong => JumpLongMeaningAussage
  | .waitInterrupt => WaitMeaningAussage
  | .stopCore => StopMeaningAussage
  | .entryDecl => EntryMeaningAussage
  | .cpuCaps => CapsMeaningAussage
  | .cpuCycles => CyclesMeaningAussage
  | .measure => MeasureMeaningAussage
  | .attest => AttestReflectsAussage ∧ AttestElseAussage
  | .suspendSystem => SuspendSystemMeaningAussage
  | .suspendCore => SuspendCoreMeaningAussage
  | .resumeArrival => ResumeMeaningAussage ∧ ResumeWiederanlaufAussage
  | .cpuUpdateMicrocode => MicrocodeMeaningAussage ∧ MicrocodeHardwareAussage
  | .startCore => StartCoreMeaningAussage ∧ CoreArrivalAussage

def JointAussageExec : ExecForm → Prop
  | .jump => JumpJointAussage
  | .jumpLong => JumpLongJointAussage
  | .waitInterrupt => WaitJointAussage
  | .stopCore => StopJointAussage
  | .cpuCaps => CapsJointAussage
  | .cpuCycles => CyclesJointAussage
  | .measure => MeasureJointAussage
  | .attest => AttestJointAussage ∧ MeasureAttestJointAussage
  | .suspendSystem => SuspendSystemJointAussage
  | .suspendCore => SuspendCoreJointAussage
  | .resumeArrival => ResumeJointAussage
  | .cpuUpdateMicrocode => MicrocodeJointAussage
  | .startCore => StartCoreJointAussage
  | form => ExecErfuellbarAussage form

/-- A system suspend takes the else channel when the sleep service withholds its answer and keeps
     the core running; an accepted request parks the core without a terminal halt. Arguments and
     the durable tables stay in the frame, so nothing pre-suspend is reused unchecked. -/
def StateDeclAussage : Prop :=
  execObligationsKern .stateDecl ∧ StateDeclMeaningAussage ∧ ExecErfuellbarAussage .stateDecl

def JumpAussage : Prop :=
  execObligationsKern .jump ∧ JumpMeaningAussage ∧ JumpJointAussage

def JumpLongAussage : Prop :=
  execObligationsKern .jumpLong ∧ JumpLongMeaningAussage ∧ JumpLongJointAussage

def WaitAussage : Prop :=
  execObligationsKern .waitInterrupt ∧ WaitMeaningAussage ∧ WaitJointAussage

def StopAussage : Prop :=
  execObligationsKern .stopCore ∧ StopMeaningAussage ∧ StopJointAussage

def EntryAussage : Prop :=
  execObligationsKern .entryDecl ∧ EntryMeaningAussage ∧ ExecErfuellbarAussage .entryDecl

def CapsAussage : Prop :=
  execObligationsKern .cpuCaps ∧ CapsMeaningAussage ∧ CapsJointAussage

def CyclesAussage : Prop :=
  execObligationsKern .cpuCycles ∧ CyclesMeaningAussage ∧ CyclesJointAussage

def MeasureAussage : Prop :=
  execObligationsKern .measure ∧ MeasureMeaningAussage ∧ MeasureJointAussage

def AttestAussage : Prop :=
  execObligationsKern .attest ∧ AttestReflectsAussage ∧ AttestElseAussage ∧
    AttestJointAussage ∧ MeasureAttestJointAussage

def statementsExec (constructor : Lean.Name) (form : ExecForm) : RegistryStatements constructor .surface where
  realization := .surface (ExecParseAussage form ∧ ExecInversionAussage form ∧
    ExecEindeutigAussage form ∧ ExecDruckAussage form)
    (ExecElaboriertAussage form) (ExecRealisiertAussage form)
  acceptanceRule := ExecAnnahmeAussage form ∧ ExecAussenLokalAussage form ∧ MeaningAussageExec form
  idealRule := ExecIdealAussage form
  unitsAndCommutation := ExecEinheitAussage form
  implementationRule := ExecImplAussage form
  preservation := ExecErhaltungAussage form ∧ ExecFortschrittAussage form ∧
    ExecRegelSicherAussage form ∧ ExecRegelAntwortSicherAussage form ∧ ExecKostenAussage form ∧
    ExecSchrankenAussage ∧ ExecEtikettenAussage ∧ ExecFlussAussage
  jointlySatisfiable := JointAussageExec form

def schemaExec (constructor : Lean.Name) : RegistrySchema constructor :=
  let form := if constructor == ``ExecTree.stateDecl then ExecForm.stateDecl
    else if constructor == ``ExecTree.jump then .jump
    else if constructor == ``ExecTree.jumpLong then .jumpLong
    else if constructor == ``ExecTree.waitInterrupt then .waitInterrupt
    else if constructor == ``ExecTree.stopCore then .stopCore
    else if constructor == ``ExecTree.entryDecl then .entryDecl
    else if constructor == ``ExecTree.cpuCaps then .cpuCaps
    else if constructor == ``ExecTree.cpuCycles then .cpuCycles
    else if constructor == ``ExecTree.suspendSystem then .suspendSystem
    else if constructor == ``ExecTree.suspendCore then .suspendCore
    else if constructor == ``ExecTree.resumeArrival then .resumeArrival
    else if constructor == ``ExecTree.measure then .measure
    else if constructor == ``ExecTree.attest then .attest
    else if constructor == ``ExecTree.cpuUpdateMicrocode then .cpuUpdateMicrocode
    else ExecForm.startCore
  ⟨.surface, statementsExec constructor form⟩

end Gabbro.Core.Ast.LowLevel
