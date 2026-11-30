module

public import Core.Ast.LowLevel.Exec.Irq.Proofs.Real
public import Core.Ast.LowLevel.Exec.Irq.Proofs.Nested

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine Waechter
open Gabbro.Core.Annahme
open Gabbro.Core.Aussen

/-- Entering a handler keeps the core mask and floor and restores the pre-entry
    NMI state, so a vector deliverable before the entry stays deliverable inside
    the handler. This is what makes a nested acceptance possible. -/
theorem irqDelivery_enter (s : IrqState) (k : Nat) (first second : IrqOffer)
    (hdeliverable : irqDelivery s k second) :
    irqDelivery (irqEnter s k first) k second := by
  rcases hdeliverable with ⟨accepts, floor⟩
  unfold irqDelivery irqEnter
  rw [Function.update_self]
  simp only [KernZustand.NimmtAn, KernZustand.unterbrechen, Bool.false_or]
  exact ⟨accepts, floor⟩

/-- **Non-degeneracy of the nested-interruption premise bundle.** There is an
    elaborated arrival form whose first offer is delivered at the entry thread,
    whose second offer is delivered inside the first handler, whose two
    implementation interruption points are present, and whose two saved frames
    are restored bit for bit. No compiler run is involved. -/
def IrqVerschachteltErfuellbarAussage : Prop :=
  ∃ (k : Katalog) (scope : IrqScope) (tree : IrqTree .interruptsOff) (op : IrqInstruction)
    (first second : IrqOffer) (s : IrqState),
    elaborateIrq scope tree = some op ∧
    irqDelivery s (irqCore entryContext) first ∧
    ((irqUnit k op).system.regel op).impl entryContext s () []
      (irqEnter s (irqCore entryContext) first) ∧
    irqDelivery (irqEnter s (irqCore entryContext) first) (irqCore entryContext) second ∧
    ((irqUnit k op).system.regel op).impl
      (.handler (irqCore entryContext) second.vector 0)
      (irqEnter s (irqCore entryContext) first) () []
      (irqEnter (irqEnter s (irqCore entryContext) first) (irqCore entryContext) second) ∧
    irqLeaveN (irqEnterN s (irqCore entryContext) [first, second])
      (irqCore entryContext) 2 = s

/-- The canonical unmasked arrival frame accepts vector 0, then vector 1 inside
    its handler; both implementation points are interruption choices and the
    nested return restores the starting state. -/
theorem irqVerschachteltErfuellbar : IrqVerschachteltErfuellbarAussage := by
  let op : IrqInstruction := .maskInterrupts
  let first : IrqOffer := ⟨0, 0⟩
  let second : IrqOffer := ⟨1, 0⟩
  let s : IrqState := irqRefState op
  let k0 : Nat := irqCore entryContext
  have hdeliverableFirst : irqDelivery s k0 first := by
    change irqDelivery (irqRefState op) (irqCore entryContext) ⟨0, 0⟩
    exact irqRefDelivery op
  have hdeliverableSecond : irqDelivery s k0 second := by
    change irqDelivery (irqRefState op) (irqCore entryContext) ⟨1, 0⟩
    unfold irqDelivery irqCore
    simp only [KernZustand.NimmtAn, irqRefState, irqProgram, irqBoot, I.startzustand,
      Zustand.start, Function.update_self]
    exact ⟨⟨trivial, trivial⟩, Nat.zero_le _⟩
  have himplFirst : ((irqUnit Plattform.x86_64.katalog op).system.regel op).impl
      entryContext s () [] (irqEnter s k0 first) := by
    change IrqInstruction.impl op entryContext s () [] (irqEnter s k0 first)
    exact Or.inr ⟨first, hdeliverableFirst, rfl, rfl⟩
  have hdeliverableNested : irqDelivery (irqEnter s k0 first) k0 second :=
    irqDelivery_enter s k0 first second hdeliverableSecond
  have himplNested : ((irqUnit Plattform.x86_64.katalog op).system.regel op).impl
      (.handler k0 second.vector 0) (irqEnter s k0 first) () []
      (irqEnter (irqEnter s k0 first) k0 second) := by
    change IrqInstruction.impl op (.handler k0 second.vector 0) (irqEnter s k0 first) () []
      (irqEnter (irqEnter s k0 first) k0 second)
    exact Or.inr ⟨second, hdeliverableNested, rfl, rfl⟩
  have hrestore : irqLeaveN (irqEnterN s k0 [first, second]) k0 2 = s :=
    irqVerschachteltRahmen s k0 [first, second]
  refine ⟨Plattform.x86_64.katalog, {}, IrqTree.interruptsOff, op, first, second, s,
    rfl, hdeliverableFirst, himplFirst, hdeliverableNested, ?_, hrestore⟩
  simpa only [k0] using himplNested

end Gabbro.Core.Ast.LowLevel
