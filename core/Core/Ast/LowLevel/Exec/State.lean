module

public import Core.Ast.LowLevel.Syntax
public import Core.Maschine.Start
public import Core.Katalog.Rows.Attestation

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- Operand width of a declared execution state (16, 32 or 64). -/
inductive ExecWidth where
  | w16
  | w32
  | w64
  deriving DecidableEq

def ExecWidth.bits : ExecWidth → Nat
  | .w16 => 16
  | .w32 => 32
  | .w64 => 64

/-- Privilege of a declared execution state. Lowering to user privilege is
    never a `jump long`: it is `enter guest` (§4.7, later group). -/
inductive ExecPrivilege where
  | machine
  | hypervisor
  | kernel
  | user
  deriving DecidableEq

/-- Whether translation is active in the state. -/
inductive ExecTranslation where
  | off
  | on
  deriving DecidableEq

/-- Declared guards of a state: no-execute, user-memory access only through
    the guest-copy rule, no execution of user pages. -/
inductive ExecGuard where
  | noExecute
  | userAccessGate
  | noUserExec
  deriving DecidableEq

/-- A declared neutral execution state (§4.1). -/
structure ExecStateDecl where
  widthBits : Nat
  privilege : ExecPrivilege
  translation : ExecTranslation
  guards : List ExecGuard
  deriving DecidableEq

def ExecStateDecl.wellformed (decl : ExecStateDecl) : Prop :=
  (decl.widthBits = 16 ∨ decl.widthBits = 32 ∨ decl.widthBits = 64)

instance (decl : ExecStateDecl) : Decidable decl.wellformed :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- The neutral 16-bit arrival state: 16-bit register width, translation off.
    This is the data a target row's 16-bit entry (such as the x86 reset state)
    arrives in; no boot form names an architecture. -/
def arrival16 : ExecStateDecl := ⟨16, .machine, .off, []⟩

theorem arrival16_wellformed : arrival16.wellformed := by decide

/-- A 16-bit arrival state exists as data: wellformed, 16-bit width,
    translation off. -/
def ArrivalState16BitAussage : Prop :=
  ∃ decl : ExecStateDecl,
    decl.wellformed ∧ decl.widthBits = 16 ∧ decl.translation = .off

theorem arrivalState16Bit : ArrivalState16BitAussage :=
  ⟨arrival16, arrival16_wellformed, rfl, rfl⟩

/-- Widths outside 16, 32 and 64 are refused: no such arrival state is
    wellformed. This is the counterprogram to the neutral arrival state. -/
def ArrivalStateRefusalAussage : Prop :=
  ∀ decl : ExecStateDecl, decl.widthBits = 12 → ¬ decl.wellformed

theorem arrivalStateRefusal : ArrivalStateRefusalAussage := by
  intro decl h
  simp only [ExecStateDecl.wellformed, h]
  decide

/-- Entry kinds (§4.4). `nonmaskable`, `machineCheck` and `fatal` are not
    blocked by the ordinary interrupt mask; the checker allows only
    lock-free code there, on a declared own stack. -/
inductive EntryKind where
  | interrupt
  | exception
  | nonmaskable
  | machineCheck
  | fatal
  deriving DecidableEq

def EntryKind.needsOwnStack : EntryKind → Bool
  | .nonmaskable => true
  | .machineCheck => true
  | .fatal => true
  | .interrupt => false
  | .exception => false

def EntryKind.needsPriority : EntryKind → Bool
  | .interrupt => true
  | .exception => false
  | .nonmaskable => false
  | .machineCheck => false
  | .fatal => false

/-- Entry stack: shared per-core stack or a declared own stack. -/
inductive EntryStack where
  | perCore
  | own
  deriving DecidableEq

/-- A source scope associates code items with the state they run in, and
    states, spaces and stacks with arrival slots. A slot identifies an
    object in the boundary contract, never an address. -/
structure ExecScope where
  states : List Identifier
  spaces : List Identifier
  stapel : List Identifier
  code : List (Identifier × Identifier)
  entries : List Identifier
  werte : List Identifier := []
  features : List Identifier := []

def ExecScope.slotState (scope : ExecScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.states.map Subtype.val)

def ExecScope.slotSpace (scope : ExecScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.spaces.map Subtype.val)

def ExecScope.slotStack (scope : ExecScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.stapel.map Subtype.val)

def ExecScope.slotCode (scope : ExecScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val ((scope.code.map Prod.fst).map Subtype.val)

def ExecScope.codeState (scope : ExecScope) (name : Identifier) : Option Nat := do
  let (_, state) ← scope.code.find? (fun p => p.1.val == name.val)
  scope.slotState state

/-- A reported value is bound to an arrival slot, never to an address. -/
def ExecScope.slotWert (scope : ExecScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.werte.map Subtype.val)

/-- A feature is named by the arrival scope, never by the source program's
    arithmetic; an unknown name is refused rather than guessed. -/
def ExecScope.slotFeature (scope : ExecScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.features.map Subtype.val)

/-- Observable outcome of one execution occurrence. -/
inductive ExecResult where
  | stateDeclared (slot : Nat)
  | jumped (target state : Nat)
  | jumpedLong (target dest : Nat)
  | waited
  | stopped
  | entryDeclared (name : Identifier)
  | capsRead (destination : Nat) (feature : Option Nat)
  | capsElse (handler : Nat)
  | cyclesRead (destination : Nat)
  | measured (entry : MeasurementEntry)
  | attested (quote : Quote)
  | attestFailed (handler : Nat)
  /-- A suspend request accepted by the platform: the core rests, the resume code item and the
      failure handler are recorded as slots. -/
  | systemSuspended (resume : Nat) (failure : Nat)
  | systemSuspendElse (failure : Nat)
  | coreSuspended (resume : Nat)
  | resumed (state : Nat) (generation : Nat)
  /-- A microcode revision found in the platform catalogue, and a blob whose revision has no row. -/
  | microcodeUpdated (revision : Nat)
  | microcodeElse (failure : Nat)
  /-- A further core started at its arrival frame, and a failed start taking the else channel. -/
  | coreStarted (core : Nat) (target : Nat)
  | coreStartElse (failure : Nat)

/-- One catalogue row per supported microcode revision. The platform names the rows; a program
     names a blob and never writes a row. The target table of a row is the `T` for which `Hardware T`
     holds once that revision is active. -/
structure MicrocodeRow where
  revision : Nat
  ziel : ZielDaten
  deriving DecidableEq, Repr

/-- A row is admitted for a platform exactly when its target table is the platform's table. -/
def microcodeRowAdmittedStatement (k : Katalog) (row : MicrocodeRow) : Prop :=
  row.ziel = k.plattform.ziel

instance (k : Katalog) (row : MicrocodeRow) : Decidable (microcodeRowAdmittedStatement k row) :=
  inferInstanceAs (Decidable (row.ziel = k.plattform.ziel))

/-- The hardware assumption after an update: `Hardware T` holds with the row of the active revision
     on every core, so the environment's target table is exactly the active row's table. -/
def MicrocodeHardwareAussage : Prop :=
  ∀ (k : Katalog) (h : Umgebung) (row : MicrocodeRow),
    Hardware k h → microcodeRowAdmittedStatement k row →
      Hardware k h ∧ h.ziel = row.ziel

theorem microcodeHardware : MicrocodeHardwareAussage := by
  intro k h row hw admitted
  exact ⟨hw, hw.ziel.trans admitted.symm⟩

/-- The row kind is not empty: the platform's own target table gives an admitted row. -/
theorem microcodeRow_satisfiable (k : Katalog) (r : Nat) :
    ∃ row, microcodeRowAdmittedStatement k row ∧ row.revision = r := by
  exact ⟨⟨r, k.plattform.ziel⟩, rfl, rfl⟩

/-- Refusing a row whose target differs is not vacuous when two targets differ. -/
theorem microcodeRow_nontrivial : ∃ k row, ¬ microcodeRowAdmittedStatement k row := by
  refine ⟨Plattform.x86_64.katalog, ⟨0, Plattform.aarch64.katalog.plattform.ziel⟩, ?_⟩
  intro admitted
  have hreg := congrArg ZielDaten.registerCount admitted
  change 31 = 16 at hreg
  omega

/-- The neutral per-core execution frame: declared states, the current
    state (the first declared state is the arrival state), the active
    space, abstract stack and space capabilities handed by the arrival
    contract, the installed vector entries, and whether the core stopped. -/
structure ExecFrame where
  pc : Nat := 0
  states : List ExecStateDecl := []
  current : Option Nat := none
  activeSpace : Option Nat := none
  halted : Bool := false
  stapel : List Nat := []
  spaces : List Nat := []
  entries : List (Identifier × EntryKind) := []
  result : Option ExecResult := none
  /-- Data slots filled by capability and cycle reads. A slot is bound by the
      arrival contract, never by a numeric address; `none` means not reported. -/
  werte : Nat → Option Nat := fun _ => none
  /-- The measurement log, the selected catalogue row and the last quote. The log is part of the
      machine state: only `measure` extends it, and every `attest` quote is formed from it. -/
  attestation : AttestationState := {}
  /-- The resume generation, advanced by every accepted suspend/resume pair. -/
  generation : Nat := 0
  /-- Whether this core rests in a suspend state. A suspended core never takes a terminal halt. -/
  suspended : Bool := false
  /-- Catalogue rows named by the platform, one per supported microcode revision. A program never
      writes a row; it only presents a blob whose revision is checked against this table. -/
  microcodeRows : List MicrocodeRow := []
  /-- The active microcode revision, set by a successful `cpu.update microcode`. -/
  activeRevision : Option Nat := none
  /-- The arrival state slot declared by `resume arrival`; `none` until the platform declares it. -/
  resumeSlot : Option Nat := none
  /-- The answer of the selected sleep/start service row, supplied by the arrival contract. A
      withheld answer takes the source form's `else` channel; the program never writes this field. -/
  serviceAntwort : Bool := true

/-- Volatile part of an execution frame. A resume arrival discards exactly these fields; the
     declared states, entries, stacks, spaces and microcode rows are re-established by the generated
     resume path and survive. -/
def ExecFrame.verwerfen (frame : ExecFrame) : ExecFrame :=
  { frame with werte := fun _ => none, result := none, halted := false, suspended := false }

abbrev ExecState := Maschine.Zustand PUnit Nat UInt8 PUnit ExecFrame PUnit

end Gabbro.Core.Ast.LowLevel
