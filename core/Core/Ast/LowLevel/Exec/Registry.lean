module

public import Core.Ast.LowLevel.Exec.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Waechter Katalog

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
  | form => ExecErfuellbarAussage form

def JointAussageExec : ExecForm → Prop
  | .jump => JumpJointAussage
  | .jumpLong => JumpLongJointAussage
  | .waitInterrupt => WaitJointAussage
  | .stopCore => StopJointAussage
  | .cpuCaps => CapsJointAussage
  | .cpuCycles => CyclesJointAussage
  | .measure => MeasureJointAussage
  | .attest => AttestJointAussage ∧ MeasureAttestJointAussage
  | form => ExecErfuellbarAussage form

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
    else ExecForm.attest
  ⟨.surface, statementsExec constructor form⟩

end Gabbro.Core.Ast.LowLevel
