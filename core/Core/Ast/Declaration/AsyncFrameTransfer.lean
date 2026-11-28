module
public import Core.Ast.Declaration.AsyncFrame
import Core.Ast.Semantik.Runtime.ValueCoercion

@[expose] public section
namespace Gabbro.Core.Ast.Semantik
open Maschine

/-- The first instruction of each consuming poll arm overwrites the private
    dispatch temporary before the continuation can execute. The Boolean
    sentinel cannot be decoded as the generated frame variant. -/
def AsyncFrameLayout.clearDispatch (slot : Nat) : Befehl :=
  .wahrheitswert slot false

/-- The proposed poll prologue uses two existing private instructions. At the
    continuation entry the payload has reached the locals and the dispatch
    temporary no longer yields a frame. A lowering must put the overwrite at
    every branch offset and prove that this temporary is private to the
    prologue. Authority transfer and source-level linearity are separate
    obligations. -/
def AsyncFrameTransferAussage : Prop :=
  ∀ (layout : AsyncFrameLayout) (slot : Nat) (phase : Fin layout.cases.length)
    (payload : Wert ((layout.cases.get phase).getD .productEnd)) (frame poll : Rahmen),
    variantActual (layout.cases.get phase) (frame.temp slot) = some payload →
    poll.temp slot = ((layout.save slot phase).auswerten frame).temp slot →
    ∃ offset, layout.branches[phase.val]? = some (offset, (layout.cases.get phase).isSome) ∧
      let resumed := (layout.resume slot).auswerten poll
      let next := (AsyncFrameLayout.clearDispatch slot).auswerten resumed
      next.pc = poll.pc + offset + 1 ∧
      next.lokale = (if (layout.cases.get phase).isSome
        then variantPayload (layout.cases.get phase) payload :: poll.lokale else poll.lokale) ∧
      (next.temp slot).bind (wertAls layout.type) = none ∧
      ∀ other, other ≠ slot → next.temp other = poll.temp other

theorem asyncFrameTransfer : AsyncFrameTransferAussage := by
  intro layout slot phase payload frame poll actual same
  obtain ⟨_, offset, branch, resume⟩ := asyncFrameResume layout slot phase payload frame actual
  refine ⟨offset, branch, ?_⟩
  dsimp only
  rw [resume poll same]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [AsyncFrameLayout.clearDispatch, Befehl.auswerten, Rahmen.schreibe,
      Function.update_self, Option.bind_some]
    change (wertAls (variantValueType layout.name.val (layout.phases.map AsyncPhase.label)
      layout.cases) ⟨.bool, false⟩) = none
    have distinct : Ty.bool ≠ variantValueType layout.name.val
        (layout.phases.map AsyncPhase.label) layout.cases := by
      intro eq
      cases eq
    unfold variantValueType at distinct
    simp only [variantValueType, wertAls, dif_neg distinct]
  · intro other distinct
    exact Function.update_of_ne distinct _ _

/-- Both payload shapes are admitted by the same prologue. Choosing the
    post-save frame as the poll frame exhibits the two transfer premises
    jointly without requiring a compiler run. -/
def AsyncFrameTransferErfuellbarAussage : Prop :=
  ∃ (layout : AsyncFrameLayout) (present empty : Fin layout.cases.length) (frame : Rahmen),
    present ≠ empty ∧ (layout.cases.get present).isSome = true ∧
      (layout.cases.get empty).isSome = false ∧
      ∀ phase, phase = present ∨ phase = empty →
        ∃ (payload : Wert ((layout.cases.get phase).getD .productEnd)) (poll : Rahmen),
          variantActual (layout.cases.get phase) (frame.temp 0) = some payload ∧
          poll.temp 0 = ((layout.save 0 phase).auswerten frame).temp 0

theorem asyncFrameTransfer_erfuellbar : AsyncFrameTransferErfuellbarAussage := by
  obtain ⟨layout, present, empty, frame, distinct, payload, noPayload, has, lacks, take, skip⟩ :=
    asyncFrameResume_erfuellbar
  refine ⟨layout, present, empty, frame, distinct, has, lacks, ?_⟩
  intro phase h
  rcases h with h | h
  · subst phase
    exact ⟨payload, (layout.save 0 present).auswerten frame, take, rfl⟩
  · subst phase
    exact ⟨noPayload, (layout.save 0 empty).auswerten frame, skip, rfl⟩

end Gabbro.Core.Ast.Semantik
