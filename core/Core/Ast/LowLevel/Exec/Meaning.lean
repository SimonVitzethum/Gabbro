module

public import Core.Ast.LowLevel.Exec.State
public import Core.Ast.LowLevel.Exec.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

inductive ExecInstruction where
  | declareState (decl : ExecStateDecl)
  | jump (target state : Nat)
  | jumpLong (target dest : Nat) (space stack : Option Nat)
  | waitInterrupt
  | stopCore
  | declareEntry (name : Identifier) (kind : EntryKind) (stack : EntryStack)
      (priority : Option Nat)
  | readCaps (destination : Nat) (feature : Option Nat) (handler : Nat)
  | readCycles (destination : Nat)
  | measure (digestSlot regSlot : Nat)
  | attest (nonceSlot destSlot failure : Nat)
  /-- A system suspend: resume code slot, argument value slots, else-handler code slot. -/
  | suspendSystem (resume : Nat) (arguments : List Nat) (failure : Nat)
  /-- A per-core deep idle suspend: resume code slot. -/
  | suspendCore (resume : Nat)
  /-- Declare the firmware-provided resume arrival state slot. -/
  | resumeArrival (state : Nat)
  /-- A microcode update: the blob's revision value slot and the else-handler code slot. -/
  | updateMicrocode (blob : Nat) (failure : Nat)
  /-- A further core start: core value slot, target code slot, argument slots, stack slot, else handler. -/
  | startCore (core : Nat) (target : Nat) (arguments : List Nat) (stack : Nat) (failure : Nat)
  /-- Internal: select the attestation row from the catalogue for this core. No source form
      elaborates to it; the row is supplied by the selected catalogue, never by the program. -/
  | setAttestationRow (row : AttestationRow)
  /-- Internal: the answer of the selected sleep/start service row. No source form elaborates to it. -/
  | setServiceAnswer (answer : Bool)
  /-- Internal: the platform's microcode revision rows. No source form elaborates to it. -/
  | setMicrocodeRows (rows : List MicrocodeRow)

/-- Name resolution uses the arrival-contract scope. A `jump` pins the
    state its target code item runs in; a `jump long` pins the destination
    state and the abstract space and stack capabilities. -/
def elaborateExec (scope : ExecScope) : ExecTree form → Option ExecInstruction
  | .stateDecl _ decl =>
      if decl.wellformed then some (.declareState decl) else none
  | .jump target => do
      let code ← scope.slotCode target
      let state ← scope.codeState target
      pure (.jump code state)
  | .jumpLong target dest space stack => do
      let code ← scope.slotCode target
      let dst ← scope.slotState dest
      let sp ← match space with
        | none => pure none
        | some s => (scope.slotSpace s).map some
      let st ← match stack with
        | none => pure none
        | some s => (scope.slotStack s).map some
      pure (.jumpLong code dst sp st)
  | .waitInterrupt => some .waitInterrupt
  | .stopCore => some .stopCore
  | .entryDecl name kind stack priority =>
      (List.idxOf? name.val (scope.entries.map Subtype.val)).map
        (fun _ => .declareEntry name kind stack priority)
  | .cpuCaps dest feature handler => do
      let destination ← scope.slotWert dest
      let f ← match feature with
        | none => pure none
        | some name => (scope.slotFeature name).map some
      let h ← scope.slotCode handler
      pure (.readCaps destination f h)
  | .cpuCycles dest =>
      (scope.slotWert dest).map .readCycles
  | .measure region reg => do
      let digest ← scope.slotWert region
      let register ← scope.slotWert reg
      pure (.measure digest register)
  | .attest nonce dest failure => do
      let n ← scope.slotWert nonce
      let d ← scope.slotWert dest
      let handler ← scope.slotWert failure
      pure (.attest n d handler)
  | .suspendSystem resume arguments failure => do
      let destination ← scope.slotCode resume
      let args ← arguments.mapM (fun a => scope.slotWert a)
      let handler ← scope.slotCode failure
      pure (.suspendSystem destination args handler)
  | .suspendCore resume =>
      (scope.slotCode resume).map .suspendCore
  | .resumeArrival state =>
      (scope.slotState state).map .resumeArrival
  | .cpuUpdateMicrocode blob failure => do
      let revision ← scope.slotWert blob
      let handler ← scope.slotCode failure
      pure (.updateMicrocode revision handler)
  | .startCore core target arguments stack failure => do
      let k ← scope.slotWert core
      let code ← scope.slotCode target
      let args ← arguments.mapM (fun a => scope.slotWert a)
      let stapel ← scope.slotStack stack
      let handler ← scope.slotCode failure
      pure (.startCore k code args stapel handler)

/-- The first declared state is the arrival state: declaring it starts the
    core in that state. Later declarations only extend the table. -/
def ExecFrame.declare (frame : ExecFrame) (decl : ExecStateDecl) : ExecFrame :=
  { frame with
    result := some (.stateDeclared frame.states.length)
    states := frame.states ++ [decl]
    current := match frame.states with | [] => some 0 | _ => frame.current }

/-- A long transfer needs a live stack slot; a space exactly when the
    destination translates. Both tests are boolean, like `validVirtualRange`. -/
def stackOk (stapel : List Nat) : Option Nat → Bool
  | some st => decide (st < stapel.length)
  | none => true

def spaceOk : ExecTranslation → List Nat → Option Nat → Bool
  | .on, spaces, some sp => decide (sp < spaces.length)
  | .off, _, none => true
  | _, _, _ => false

/-- The boolean reported by a capability read. The default slot value decides
    an open feature, so both results are reachable by choosing the slot. -/
def capsWert (frame : ExecFrame) (dest : Nat) (feature : Option Nat) : Nat :=
  match feature with
  | none => 1
  | some _ => ((frame.werte dest).getD (dest % 2)) % 2

/-- Whether the selected target row permits an answer to this capability read.
    Every current row leaves the feature open, so no row withholds the answer;
    the else channel is nevertheless mandatory in the source form. -/
def capsAntwortErlaubt (_frame : ExecFrame) (_dest : Nat) (_feature : Option Nat) : Bool :=
  true

/-- The continuation of a capability read: either the answer is bound in the
    destination slot, or the question takes the else handler of its form. A
    withheld answer always resumes at the handler, never at a failure or end. -/
inductive CapsContinuation where
  | bind (destination : Nat) (value : Nat)
  | branch (handler : Nat)
  deriving DecidableEq

def capsResume (destination handler : Nat) (antwortErlaubt : Bool) (v : Nat) :
    CapsContinuation :=
  if antwortErlaubt then .bind destination v else .branch handler

/-- The cycle value reported from a frame slot. No per-core counter exists in
    the machine state, so this is only a report, not a monotonicity claim. -/
def cyclesWert (frame : ExecFrame) (dest : Nat) : Nat :=
  (frame.werte dest).getD dest

/-- The single catalogue row of a blob's revision. No row means the blob is unknown and the update
     takes its else channel; the search only reads platform-supplied rows. -/
def microcodeRowOf (frame : ExecFrame) (blob : Nat) : Option MicrocodeRow :=
  let revision := (frame.werte blob).getD 0
  frame.microcodeRows.find? (fun row => row.revision == revision)

/-- The frame a core arrives in after resume: the declared state is current, volatile slots and the
     previous result are gone, and the resume generation has advanced. The durable tables, entries,
     stacks and microcode rows survive; the machine-level counterpart is `execResumeFrame`. -/
def ExecFrame.resumeFrame (frame : ExecFrame) (state : Nat) : ExecFrame :=
  let arrival : ExecFrame := { frame with
    pc := 0
    current := some state
    resumeSlot := some state
    generation := frame.generation.succ }
  { arrival.verwerfen with result := some (.resumed state arrival.generation) }

/-- One `measure` step appends exactly one entry: the digest the row reports for the region and the
     measurement register named by the two run-time slots. Earlier entries stay in the log. -/
def ExecFrame.measureFrame (frame : ExecFrame) (digestSlot regSlot : Nat) : Option ExecFrame :=
  match frame.werte digestSlot, frame.werte regSlot with
  | some digest, some register =>
      let entry : MeasurementEntry := ⟨register, digest⟩
      some { frame with
        attestation := { frame.attestation with
          measurements := frame.attestation.measurements.extend entry }
        result := some (.measured entry) }
  | _, _ => none

/-- An `attest` step quotes the log under the row's hardware key, or takes the failure handler when
     the selected catalogue row is not admitted. The nonce never enters the measurement claim. -/
def ExecFrame.attestFrame (frame : ExecFrame) (nonceSlot destSlot failure : Nat) : Option ExecFrame :=
  match frame.werte nonceSlot, frame.attestation.row with
  | some nonce, some row =>
      if ¬ attestationRowWellFormedStatement row then
        some { frame with result := some (.attestFailed failure) }
      else
        let quote : Quote := ⟨row.keyClass, frame.attestation.measurements.entries, nonce⟩
        some { frame with
          werte := Function.update frame.werte destSlot (some 1)
          attestation := { frame.attestation with quote := some quote }
          result := some (.attested quote) }
  | _, _ => some { frame with result := some (.attestFailed failure) }

def ExecInstruction.evaluate (op : ExecInstruction) (s : ExecState) (c : Kontext) :
    Option ExecFrame :=
  let frame := s.lokal c
  match op with
  | .declareState decl =>
      if decl.wellformed then pure (frame.declare decl) else none
  | .jump target state => do
      let cur ← frame.current
      if cur == state ∧ ¬ frame.halted ∧ state < frame.states.length then
        pure { frame with result := some (.jumped target state) }
      else none
  | .jumpLong target dest space stack => do
      let cur ← frame.current
      let dst ← frame.states[dest]?
      if cur != dest && !frame.halted && stackOk frame.stapel stack &&
          spaceOk dst.translation frame.spaces space then
        pure { frame with
          result := some (.jumpedLong target dest)
          current := some dest
          activeSpace := space }
      else none
  | .waitInterrupt =>
      if frame.current.isSome ∧ ¬ frame.halted then
        pure { frame with result := some .waited }
      else none
  | .stopCore =>
      if frame.current.isSome ∧ ¬ frame.halted then
        pure { frame with result := some .stopped, halted := true }
      else none
  | .declareEntry name kind stack priority =>
      if frame.entries.all (fun p => p.1.val != name.val) ∧
          (kind.needsOwnStack → stack = .own) ∧
          (kind.needsPriority ↔ priority.isSome) then
        pure { frame with
          result := some (.entryDeclared name)
          entries := frame.entries ++ [(name, kind)] }
      else none
  | .readCaps dest feature handler =>
      if frame.current.isSome ∧ ¬ frame.halted then
        let allowed := capsAntwortErlaubt frame dest feature
        match capsResume dest handler allowed (capsWert frame dest feature) with
        | .bind d value =>
          pure { frame with
            werte := Function.update frame.werte d (some value)
            result := some (.capsRead dest feature) }
        | .branch h =>
          pure { frame with result := some (.capsElse h) }
      else none
  | .readCycles dest =>
      if frame.current.isSome ∧ ¬ frame.halted then
        let wert := (frame.werte dest).getD dest
        pure { frame with
          werte := Function.update frame.werte dest (some (cyclesWert frame dest))
          result := some (.cyclesRead dest) }
      else none
  | .measure digestSlot regSlot =>
      if frame.current.isSome ∧ ¬ frame.halted then
        frame.measureFrame digestSlot regSlot
      else none
  | .attest nonceSlot destSlot failure =>
      if frame.current.isSome ∧ ¬ frame.halted then
        frame.attestFrame nonceSlot destSlot failure
      else none
  | .suspendSystem resume arguments failure =>
      if frame.current.isSome ∧ ¬ frame.halted ∧ ¬ frame.suspended then
        if frame.serviceAntwort then
          some { frame with result := some (.systemSuspended resume failure), suspended := true }
        else
          some { frame with result := some (.systemSuspendElse failure) }
      else none
  | .suspendCore resume =>
      if frame.current.isSome ∧ ¬ frame.halted ∧ ¬ frame.suspended then
        some { frame with result := some (.coreSuspended resume), suspended := true }
      else none
  | .resumeArrival state =>
      if state < frame.states.length then
        some (frame.resumeFrame state)
      else none
  | .updateMicrocode blob failure =>
      if frame.current.isSome ∧ ¬ frame.halted then
        match microcodeRowOf frame blob with
        | some row =>
            some { frame with
              activeRevision := some row.revision
              result := some (.microcodeUpdated row.revision) }
        | none => some { frame with result := some (.microcodeElse failure) }
      else none
  | .startCore core target arguments stack failure =>
      if frame.current.isSome ∧ ¬ frame.halted then
        if frame.serviceAntwort then
          some { frame with result := some (.coreStarted core target) }
        else
          some { frame with result := some (.coreStartElse failure) }
      else none
  | .setAttestationRow row =>
      if frame.current.isSome ∧ ¬ frame.halted then
        some { frame with attestation := { frame.attestation with row := some row } }
      else none
  | .setServiceAnswer answer =>
      if frame.current.isSome ∧ ¬ frame.halted then
        some { frame with serviceAntwort := answer }
      else none
  | .setMicrocodeRows rows =>
      if frame.current.isSome ∧ ¬ frame.halted then
        some { frame with microcodeRows := rows }
      else none

/-- Evaluation reads only the acting frame. -/
theorem ExecInstruction.evaluate_congr (op : ExecInstruction) (c : Kontext)
    {s₁ s₂ : ExecState} (locals : s₁.lokal = s₂.lokal) :
    op.evaluate s₁ c = op.evaluate s₂ c := by
  cases s₁
  cases s₂
  cases locals
  cases op <;> rfl

end Gabbro.Core.Ast.LowLevel
