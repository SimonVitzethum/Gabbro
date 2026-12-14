module

public import Core.Trusted.Proofs.K3.M1.BigS.Template2

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Segment slices of `bigTemplate`: the entry at `bigOffX + k` is the entry `k` of segment `X`'s
  template. Each proof steps through the appends before the segment (`List.getElem?_append_right`,
  stopping exactly at the segment because the side condition `length ≤ k` fails there under
  `k < length`), then `List.getElem?_append_left` inside the segment.
-/

/-- Slice of the `Branch` segment. -/
theorem big_slice_branch (k : Nat) (hk : k < 12) :
    bigTemplate[bigOffBranch + k]? = (bigBranchSegT bigOffBranch)[k]? := by
  have eoff : bigOffBranch = 0 := rfl
  simp only [bigTemplate]
  repeat rw [List.getElem?_append_right (by
    simp only [bigBranchSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigQuarantineSegT_length, bigEraseSegT_length,
      bigPersistSegT_length, bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length,
      bigShareSegT_length, bigCtEqSegT_length, bigReleasedSegT_length, bigHashSegT_length,
      bigMacSegT_length, bigFenceSegT_length, bigLockSegT_length, bigMarkSegT_length,
      bigAssertSegT_length, bigSwitchSegT_length, bigAuthSegT_length, bigTailSegT_length, eoff]
    omega)]
  rw [List.getElem?_append_left (by
    simp only [bigBranchSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigQuarantineSegT_length, bigEraseSegT_length,
      bigPersistSegT_length, bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length,
      bigShareSegT_length, bigCtEqSegT_length, bigReleasedSegT_length, bigHashSegT_length,
      bigMacSegT_length, bigFenceSegT_length, bigLockSegT_length, bigMarkSegT_length,
      bigAssertSegT_length, bigSwitchSegT_length, bigAuthSegT_length, bigTailSegT_length, eoff]
    omega)]
  congr 1 <;> simp only [bigBranchSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
    bigAccessSegT_length, bigSwapSegT_length, bigQuarantineSegT_length, bigEraseSegT_length,
    bigPersistSegT_length, bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length,
    bigShareSegT_length, bigCtEqSegT_length, bigReleasedSegT_length, bigHashSegT_length,
    bigMacSegT_length, bigFenceSegT_length, bigLockSegT_length, bigMarkSegT_length,
    bigAssertSegT_length, bigSwitchSegT_length, bigAuthSegT_length, bigTailSegT_length, eoff] <;>
    omega

end Gabbro.Core.Goal.M1
