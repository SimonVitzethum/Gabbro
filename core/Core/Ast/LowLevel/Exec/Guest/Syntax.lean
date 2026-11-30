module

public import Core.Ast.LowLevel.TypeTokens
public import Core.Ast.LowLevel.Syntax
public import Core.Ast.LowLevel.Mem.Enter.Copy

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine

/-- Inventory L8 (`LOW-LEVEL-SYNTAX-PLAN` §4.7 and §4.16). Guest entry, the
    system-call entry, the two affine guest copies and the four grants. -/
inductive GuestRightForm where
  | enterGuest
  | entrySyscall
  | copyFromGuest
  | copyToGuest
  | grantPorts
  | grantDevice
  | grantCycles
  | grantRegister
  deriving DecidableEq

/-- One right held in the guest authority ledger. A grant adds a right; the
    checker never looks a right up from a number. -/
inductive GuestRight where
  | ports (portStart portEnd : Nat)
  | device (device : Nat)
  | cycles
  | register (register : Nat) (read : Bool)
  deriving DecidableEq

/-- Target-provided facts the grant decisions consult. The platform unit selects
    the row; sources never write these facts. -/
structure GuestRightPolicy where
  portLimit : Nat
  userRegisters : List Nat
  dmaDevices : List Nat
  /-- The isolation group of each DMA-capable device, from discovery (`LOW-LEVEL-SYNTAX-PLAN`
      §4.12). The group, never the bare device, is the unit of IOMMU attachment. -/
  deviceGroups : List (Nat × Nat) := []

/-- Source leaves of the eight L8 forms. Names resolve through `GuestRightScope`;
    there is no number-as-authority. -/
inductive GuestRightTree : GuestRightForm → Type where
  | enterGuest (guest : Identifier) : GuestRightTree .enterGuest
  | entrySyscall (name arguments body : Identifier) : GuestRightTree .entrySyscall
  | copyFromGuest (address count : Nat) (buffer fault : Identifier) : GuestRightTree .copyFromGuest
  | copyToGuest (address count : Nat) (buffer fault : Identifier) : GuestRightTree .copyToGuest
  | grantPorts (portStart portEnd : Nat) (guest : Identifier) : GuestRightTree .grantPorts
  | grantDevice (device : Identifier) (guest : Identifier) : GuestRightTree .grantDevice
  | grantCycles (guest : Identifier) : GuestRightTree .grantCycles
  | grantRegister (register : Nat) (guest : Identifier) (read : Bool) : GuestRightTree .grantRegister

structure GuestRightScope where
  guests : List Identifier := []
  buffers : List Identifier := []
  faults : List Identifier := []
  devices : List Identifier := []

def GuestRightScope.slotGuest (scope : GuestRightScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.guests.map Subtype.val)

def GuestRightScope.slotBuffer (scope : GuestRightScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.buffers.map Subtype.val)

def GuestRightScope.slotFault (scope : GuestRightScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.faults.map Subtype.val)

def GuestRightScope.slotDevice (scope : GuestRightScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.devices.map Subtype.val)

def guestRightSlot (names : List Identifier) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (names.map Subtype.val)

/-- Core operations of the eight forms. Copies keep the validated direction of
    `GuestCopyDirection`; the else channel carries the copied byte count. -/
inductive GuestRightInstruction where
  | enterGuest (guest : Nat)
  | entrySyscall (name arguments body : Nat)
  | copy (direction : GuestCopyDirection) (address count buffer fault : Nat)
  | grantPorts (portStart portEnd guest : Nat)
  | grantDevice (device guest : Nat)
  | grantCycles (guest : Nat)
  | grantRegister (register guest : Nat) (read : Bool)

def elaborateGuestRight (scope : GuestRightScope) : GuestRightTree form → Option GuestRightInstruction
  | .enterGuest guest => (scope.slotGuest guest).map .enterGuest
  | .entrySyscall name arguments body => do
    let nameSlot ← guestRightSlot scope.buffers name
    let argumentSlot ← guestRightSlot scope.buffers arguments
    let bodySlot ← guestRightSlot scope.buffers body
    some (.entrySyscall nameSlot argumentSlot bodySlot)
  | .copyFromGuest address count buffer fault => do
    let bufferSlot ← scope.slotBuffer buffer
    let faultSlot ← scope.slotFault fault
    some (.copy .fromGuest address count bufferSlot faultSlot)
  | .copyToGuest address count buffer fault => do
    let bufferSlot ← scope.slotBuffer buffer
    let faultSlot ← scope.slotFault fault
    some (.copy .toGuest address count bufferSlot faultSlot)
  | .grantPorts portStart portEnd guest => do
    let guestSlot ← scope.slotGuest guest
    some (.grantPorts portStart portEnd guestSlot)
  | .grantDevice device guest => do
    let deviceSlot ← scope.slotDevice device
    let guestSlot ← scope.slotGuest guest
    some (.grantDevice deviceSlot guestSlot)
  | .grantCycles guest => (scope.slotGuest guest).map .grantCycles
  | .grantRegister register guest read => do
    let guestSlot ← scope.slotGuest guest
    some (.grantRegister register guestSlot read)

end Gabbro.Core.Ast.LowLevel
