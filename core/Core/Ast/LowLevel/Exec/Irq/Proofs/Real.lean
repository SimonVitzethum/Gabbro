module

public import Core.Ast.LowLevel.Exec.Irq.Obligations
public import Core.Ast.LowLevel.Exec.Irq.Proofs.Common

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine Waechter
open Gabbro.Core.Annahme
open Gabbro.Core.Aussen

/-- Every implementation step either replays the ideal step on the same state and
    choice, or is a stuttering interruption point that machine G undoes on return. -/
theorem irqVerfeinerung (form : IrqForm) : IrqVerfeinerungAussage form := by
  intro k scope tree op _ c s w plans next h
  change IrqInstruction.impl op c s w plans next at h
  change IrqInstruction.step op c s w plans next ∨
    (plans = [] ∧ ∃ offer, irqDelivery s (irqCore c) offer ∧
      irqLeave next (irqCore c) = s)
  rcases h with hstep | ⟨offer, hdel, hnil, hnext⟩
  · exact Or.inl hstep
  · exact Or.inr ⟨hnil, offer, hdel, by rw [hnext]; exact irqEnterLeave s (irqCore c) offer⟩

/-- While an NMI runs no vector is deliverable, hence no interruption point can be
    inserted into an atomic section. -/
theorem irqAtomar : IrqAtomarAussage := by
  intro s c hnmi offer hdel
  rcases hdel with ⟨hcan, _⟩
  rw [hcan.2] at hnmi
  cases hnmi

/-- Acceptance and return are inverse on the whole state, so the saved frame is
    restored bit for bit. -/
theorem irqRahmenErhaltung : IrqRahmenErhaltungAussage := by
  intro s k offer
  exact irqEnterLeave s k offer

/-- The canonical arrival frame runs unmasked on core 0 with floor 0, so the offer
    `(0, 0)` is delivered there. -/
theorem irqRefDelivery (op : IrqInstruction) :
    irqDelivery (irqRefState op) (irqCore entryContext) ⟨0, 0⟩ := by
  unfold irqDelivery irqCore
  simp only [KernZustand.NimmtAn, irqRefState, irqProgram, irqBoot, I.startzustand,
    Zustand.start, Function.update_self]
  exact ⟨⟨trivial, trivial⟩, Nat.zero_le _⟩

/-- A jointly satisfiable premise bundle: an elaborated form whose arrival frame
    accepts an offer and takes the implementation interruption point. -/
theorem irqUnterbrechungErfuellbar : IrqUnterbrechungErfuellbarAussage := by
  let op : IrqInstruction := .maskInterrupts
  let offer : IrqOffer := ⟨0, 0⟩
  let s : IrqState := irqRefState op
  refine ⟨Plattform.x86_64.katalog, {}, IrqTree.interruptsOff, op, offer, s,
    irqEnter s (irqCore entryContext) offer, ?_⟩
  refine ⟨rfl, irqRefDelivery op, ?_, rfl⟩
  change IrqInstruction.impl op entryContext s () [] (irqEnter s (irqCore entryContext) offer)
  exact Or.inr ⟨offer, irqRefDelivery op, rfl, rfl⟩

/-- The complete implementation packet of a form. -/
theorem irqImpl (form : IrqForm) : IrqImplAussage form :=
  ⟨irqVerfeinerung form, irqAtomar, irqRahmenErhaltung, irqUnterbrechungErfuellbar⟩

end Gabbro.Core.Ast.LowLevel
