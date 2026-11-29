module

public import Core.Ast.LowLevel.DeviceLoan

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Device

open Katalog Maschine

/-- A device-side address value: the region object, the device, the device-side address of the
    start of the span and its length. The identity of the region is a handle object, never a
    number supplied by the user. -/
structure DmaValue where
  region : Nat
  device : Objekt
  address : Nat
  length : Nat
  deriving DecidableEq

/-- Lending hands the driver a value for the whole region at offset zero. -/
def LoanSession.dmaValue (device : Objekt) (session : LoanSession) : DmaValue :=
  ⟨session.region.handle.objekt, device, session.region.extent.von,
    session.region.extent.bis - session.region.extent.von⟩

/-- The value names a span inside a region that is currently lent to its device. -/
def DmaValue.valid (sessions : Objekt → Option LoanSession) (value : DmaValue) : Prop :=
  ∃ session, sessions value.device = some session ∧ session.revocation = .live ∧
    session.region.handle.objekt = value.region ∧ 0 < value.length ∧
    session.region.extent.von ≤ value.address ∧
    value.address + value.length ≤ session.region.extent.bis

inductive DmaAtOutcome where
  | selected (value : DmaValue)
  | outside (handler : Identifier)
  deriving DecidableEq

/-- Selecting a part of a DMA value checks the span at run time. A successful selection stays
    inside the value; a failed one keeps the loan state and takes the outside channel. -/
def DmaValue.at (value : DmaValue) (offset length : Nat) (handler : Identifier) : DmaAtOutcome :=
  if 0 < length ∧ offset + length ≤ value.length then
    .selected ⟨value.region, value.device, value.address + offset, length⟩
  else .outside handler

def DmaValue.atStep (loans : LoanState) (value : DmaValue) (offset length : Nat)
    (handler : Identifier) : DmaAtOutcome × LoanState :=
  (value.at offset length handler, loans)

/-- A dma_addr field names the register that bounds the length it receives. -/
structure DmaAddrField where
  device : Objekt
  row : Register
  lengthField : Register
  writable : row.write = true
  lengthWritable : lengthField.write = true
  named : row.dmaAddr = some lengthField.offset

structure DmaAddrScope where
  field : RegisterName → Option DmaAddrField
  value : Identifier → Option DmaValue

inductive DmaWriteOperand where
  | value (name : Identifier)
  | number (value : Nat)

inductive DmaWriteSource where
  | write (field : RegisterName) (operand : DmaWriteOperand)

/-- A plain number is refused; a value is accepted only for the field's own device. -/
def elaborateDmaWrite (scope : DmaAddrScope) (source : DmaWriteSource) :
    Option (DmaAddrField × DmaValue) :=
  match source with
  | .write field (.number _) => none
  | .write field (.value name) => do
    let decl ← scope.field field
    let value ← scope.value name
    if value.device = decl.device then some (decl, value) else none

/-- The two numbers a dma_addr write records: the address and the length of its value. -/
def DmaAddrWrite.values (value : DmaValue) : Nat × Nat := (value.address, value.length)

/-- A write to a dma_addr field carries a live DMA value of that same device. -/
def DmaAddrWrite (decl : DmaAddrField) (loans : LoanState) (value : DmaValue) : Prop :=
  DmaValue.valid loans.sessions value ∧ value.device = decl.device

end Gabbro.Core.Ast.LowLevel.Device
