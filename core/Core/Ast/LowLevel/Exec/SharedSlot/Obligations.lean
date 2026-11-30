module

public import Core.Ast.LowLevel.Exec.SharedSlot.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.SharedSlot

open Gabbro.Core.Text

/-- Every shared-slot form prints to exactly its canonical token production. -/
def SharedSlotPrintAussage : Prop :=
  ∀ (form : SharedSlotForm) (tree : SharedSlotTree form),
    tree.production (tree.printPieces.map PrintedToken.value)

/-- Scope resolution never invents a ring, buffer or handler: every elaborated
    copy is exactly the names looked up in the arrival scope. -/
def SharedSlotElaborateAussage : Prop :=
  ∀ (form : SharedSlotForm) (tree : SharedSlotTree form) (scope : SharedSlotScope)
    (op : SharedSlotInstruction),
    elaborateSharedSlot scope tree = some op → SharedSlotElaborationResult tree scope op

/-- The checker decision is sound and complete for its written conditions. -/
def SharedSlotAdmissibleAussage : Prop :=
  (∀ s ring slot count buffer,
    sharedSlotAdmissible s ring slot count buffer = true →
      ∃ len, slotLength s ring slot = some len ∧ s.rings.contains ring = true ∧
        s.buffers.contains buffer = true ∧ count ≤ len ∧ count ≤ s.sharedBytes ∧
        s.consumed.any (fun handled => handled.1 == ring && handled.2.1 == slot) = false) ∧
  (∀ s ring slot count buffer,
    (∃ len, slotLength s ring slot = some len ∧ s.rings.contains ring = true ∧
        s.buffers.contains buffer = true ∧ count ≤ len ∧ count ≤ s.sharedBytes ∧
        s.consumed.any (fun handled => handled.1 == ring && handled.2.1 == slot) = false) →
      sharedSlotAdmissible s ring slot count buffer = true)

/-- A failed range or rights decision takes the else channel with an unchanged
    frame. It is neither a warning nor a halt. -/
def SharedSlotElseAussage : Prop :=
  ∀ direction s ring slot count buffer handler,
    sharedSlotAdmissible s ring slot count buffer = false →
      evaluateSharedSlot direction s ring slot count buffer handler =
        some (s, .elseCopy handler)

/-- An admitted copy records the slot with its direction as handled and advances the program point;
    the result carries the same direction. -/
def SharedSlotCopiedAussage : Prop :=
  ∀ direction s ring slot count buffer handler,
    sharedSlotAdmissible s ring slot count buffer = true →
      evaluateSharedSlot direction s ring slot count buffer handler =
        some ({ s with pc := s.pc + 1, consumed := (ring, slot, direction) :: s.consumed },
          .copied count direction)

/-- The held rings and buffers are authority bound to the frame: a copy cannot
    change them in either channel. -/
def SharedSlotFrameAussage : Prop :=
  ∀ direction s ring slot count buffer handler outcome,
    evaluateSharedSlot direction s ring slot count buffer handler = some outcome →
      outcome.1.rings = s.rings ∧ outcome.1.buffers = s.buffers

/-- One admissible instance per direction: the two outcomes differ in their direction field, so the
    copied channel is non-degenerate and distinguishes a device read from a device write. -/
def CopyFromSharedSatisfiableAussage : Prop :=
  ∃ op s outcome,
    op = .copy .fromShared 0 0 4 0 0 ∧
    SharedSlotInstruction.evaluate op s = some outcome ∧ outcome.2 = .copied 4 .fromShared

def CopyToSharedSatisfiableAussage : Prop :=
  ∃ op s outcome,
    op = .copy .toShared 0 0 4 0 0 ∧
    SharedSlotInstruction.evaluate op s = some outcome ∧ outcome.2 = .copied 4 .toShared

def CopyFromSharedAussage : Prop :=
  SharedSlotPrintAussage ∧ SharedSlotElaborateAussage ∧ CopyFromSharedSatisfiableAussage

def CopyToSharedAussage : Prop :=
  SharedSlotPrintAussage ∧ SharedSlotElaborateAussage ∧ CopyToSharedSatisfiableAussage

/-- The complete proved packet of the L2.6 family. -/
def SharedSlotAussage : Prop :=
  CopyFromSharedAussage ∧ CopyToSharedAussage ∧ SharedSlotAdmissibleAussage ∧
    SharedSlotElseAussage ∧ SharedSlotCopiedAussage ∧ SharedSlotFrameAussage

end Gabbro.Core.Ast.LowLevel.SharedSlot
