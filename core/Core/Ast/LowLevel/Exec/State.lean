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
  /-- Failure handlers of `attest`, named by the arrival contract and never by an address. -/
  attestHandlers : List (Identifier × Nat) := []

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

/-- Resolve an attestation failure handler by its source name. -/
def ExecScope.attestHandler (scope : ExecScope) (name : Identifier) : Option Nat :=
  (scope.attestHandlers.find? (fun binding => binding.1.val == name.val)).map Prod.snd

/-- Observable outcome of one execution occurrence. -/
inductive ExecResult where
  | stateDeclared (slot : Nat)
  | jumped (target state : Nat)
  | jumpedLong (target dest : Nat)
  | waited
  | stopped
  | entryDeclared (name : Identifier)
  | capsRead (destination : Nat) (feature : Option Nat)
  | cyclesRead (destination : Nat)
  | measured (entry : MeasurementEntry)
  | attested (quote : Quote)
  | attestFailed (handler : Nat)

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

abbrev ExecState := Maschine.Zustand PUnit Nat UInt8 PUnit ExecFrame PUnit

end Gabbro.Core.Ast.LowLevel
