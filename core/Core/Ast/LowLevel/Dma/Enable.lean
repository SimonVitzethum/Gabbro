module

public import Core.Ast.LowLevel.Dma.Value
public import Core.Ast.LowLevel.Iommu.Attachment

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Device

open Gabbro.Core.Text Katalog Maschine

/-- The source form `enable dma d else h`. -/
structure EnableDmaSource where
  device : Identifier
  handler : Identifier

def EnableDmaSource.tokens (source : EnableDmaSource) : List Token :=
  [keyword "enable", keyword "dma", .word source.device.val, keyword "else",
    .word source.handler.val, semicolon]

def EnableDmaSource.printPieces (source : EnableDmaSource) : List PrintedToken :=
  [lowWord 'e' "nable", lowWord 'd' "ma", source.device.print,
    lowWord 'e' "lse", source.handler.print, printSemicolon]

def EnableDmaSource.Parse (text : RawText) (source : EnableDmaSource) : Prop :=
  Text.Parse (Text.tokenGrammar (fun tokens tree => tokens = EnableDmaSource.tokens tree)) text source

/-- Whether the layout L declares a register as one of the dma_addr fields it writes. -/
def declaresDmaField (declared : Register → Bool) (reg : Register) : Prop :=
  reg.dmaAddr.isSome = true → declared reg = true

/-- L declares every dma_addr field of the catalogue row. -/
def declaresAllDmaFields (declared : Register → Bool) (row : GeraeteDaten) : Prop :=
  ∀ reg ∈ row.registers, declaresDmaField declared reg

/-- The guard that lets `enable dma` succeed. Behind an IOMMU the device's isolation group must be
    attached to a DMA space; without one the device identity must equal the identity of L's
    catalogue row and L must declare all of that row's dma_addr fields. -/
def DmaEnableCheck (k : Katalog) (frame : MemFrame) (binding : Binding k)
    (device : MemDevice) (declared : Register → Bool) : Prop :=
  (k.enthaelt .iommu ∧ ∃ attachment ∈ frame.ioAttachments,
      binding.object ∈ attachment.group.devices) ∨
  (¬ k.enthaelt .iommu ∧ device.identity = some binding.row.identity ∧
      declaresAllDmaFields declared binding.row)

instance (k : Katalog) (frame : MemFrame) (binding : Binding k) (device : MemDevice)
    (declared : Register → Bool) : Decidable (DmaEnableCheck k frame binding device declared) := by
  unfold DmaEnableCheck declaresAllDmaFields declaresDmaField
  infer_instance

/-- Bus-master control is a construct-managed register: only this form writes it. -/
def setDmaEnabled (s : LoanState) (device : Objekt) (enabled : Bool) : LoanState :=
  { s with dmaEnabled := fun other => if other = device then enabled else s.dmaEnabled other }

inductive EnableDmaResult where
  | enabled
  | outside (handler : Identifier)

/-- Success sets exactly the device's bus-master bit; the else channel leaves the state untouched. -/
inductive EnableDmaStep (k : Katalog) (frame : MemFrame) (binding : Binding k)
    (device : MemDevice) (declared : Register → Bool) (c : Kontext) (before : LoanState) :
    EnableDmaResult → LoanState → Prop where
  | enabled (check : DmaEnableCheck k frame binding device declared) :
      EnableDmaStep k frame binding device declared c before .enabled
        (setDmaEnabled before binding.object true)
  | disabled (handler : Identifier) (noCheck : ¬ DmaEnableCheck k frame binding device declared) :
      EnableDmaStep k frame binding device declared c before (.outside handler) before

/-- Resolution supplies the selected device row, the device value and the layout's declared fields. -/
structure EnableDmaDenotation (k : Katalog) where
  source : EnableDmaSource
  binding : Binding k
  device : MemDevice
  declared : Register → Bool
  layout : Identifier

def EnableDmaSource.elaborate (source : EnableDmaSource) (names : LoanNames k)
    (device : MemDevice) (declared : Register → Bool) (layout : Identifier) :
    Option (EnableDmaDenotation k) := do
  let binding ← names.device source.device
  pure ⟨source, binding, device, declared, layout⟩

def EnableDmaSource.Step (source : EnableDmaSource) (denotation : EnableDmaDenotation k)
    (frame : MemFrame) (c : Kontext) (before : LoanState)
    (result : EnableDmaResult) (after : LoanState) : Prop :=
  denotation.source = source ∧
    EnableDmaStep k frame denotation.binding denotation.device denotation.declared c
      before result after

end Gabbro.Core.Ast.LowLevel.Device
