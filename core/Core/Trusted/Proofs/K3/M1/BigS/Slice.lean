module

public import Core.Trusted.Proofs.K3.M1.BigS.Template2

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Segment slices of `bigTemplate`: the entry at `bigOffX + k` is the entry `k` of segment `X`'s
  template, for `k` inside the segment. The proofs step through the appends before the segment
  (`List.getElem?_append_right` with the left list pinned, so the rewrite cannot match an inner
  append), then `List.getElem?_append_left` inside the segment; the side conditions are the
  numeral length facts discharged by `omega`.
-/

/-- Slice of the `Branch` segment. -/
theorem big_slice_branch (k : Nat) (hk : k < 12) :
    bigTemplate[bigOffBranch + k]? = (bigBranchSegT bigOffBranch)[k]? := by
  have eoff : bigOffBranch = 0 := rfl
  simp only [bigTemplate]
  conv_lhs =>
    erw [List.getElem?_append_left (l₁ := bigBranchSegT bigOffBranch)]
  · congr 1 <;> simp only [bigBranchSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigQuarantineSegT_length, bigEraseSegT_length,
      bigPersistSegT_length, bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length,
      bigShareSegT_length, bigCtEqSegT_length, bigReleasedSegT_length, bigHashSegT_length,
      bigMacSegT_length, bigFenceSegT_length, bigLockSegT_length, bigMarkSegT_length,
      bigAssertSegT_length, bigSwitchSegT_length, bigAuthSegT_length, bigTailSegT_length, eoff] <;>
      omega
  · simp only [bigBranchSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigQuarantineSegT_length, bigEraseSegT_length,
      bigPersistSegT_length, bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length,
      bigShareSegT_length, bigCtEqSegT_length, bigReleasedSegT_length, bigHashSegT_length,
      bigMacSegT_length, bigFenceSegT_length, bigLockSegT_length, bigMarkSegT_length,
      bigAssertSegT_length, bigSwitchSegT_length, bigAuthSegT_length, bigTailSegT_length, eoff]
    omega

/-- Slice of the first `AllocFree` segment. -/
theorem big_slice_allocFree1 (k : Nat) (hk : k < 17) :
    bigTemplate[bigOffAllocFree1 + k]? = (bigAllocFreeSegT bigOffAllocFree1)[k]? := by
  have eoff : bigOffAllocFree1 = 12 := rfl
  simp only [bigTemplate]
  rw [List.getElem?_append_right (l₁ := bigBranchSegT bigOffBranch),
    List.getElem?_append_left (l₁ := bigAllocFreeSegT bigOffAllocFree1)]
  · congr 1 <;> simp only [bigBranchSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigQuarantineSegT_length, bigEraseSegT_length,
      bigPersistSegT_length, bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length,
      bigShareSegT_length, bigCtEqSegT_length, bigReleasedSegT_length, bigHashSegT_length,
      bigMacSegT_length, bigFenceSegT_length, bigLockSegT_length, bigMarkSegT_length,
      bigAssertSegT_length, bigSwitchSegT_length, bigAuthSegT_length, bigTailSegT_length, eoff] <;>
      omega
  all_goals simp only [bigBranchSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
    bigAccessSegT_length, bigSwapSegT_length, bigQuarantineSegT_length, bigEraseSegT_length,
    bigPersistSegT_length, bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length,
    bigShareSegT_length, bigCtEqSegT_length, bigReleasedSegT_length, bigHashSegT_length,
    bigMacSegT_length, bigFenceSegT_length, bigLockSegT_length, bigMarkSegT_length,
    bigAssertSegT_length, bigSwitchSegT_length, bigAuthSegT_length, bigTailSegT_length, eoff] <;>
    omega

/-- Slice of the `AllocFail` segment. -/
theorem big_slice_allocFail (k : Nat) (hk : k < 5) :
    bigTemplate[bigOffAllocFail + k]? = (bigAllocFailSegT bigOffAllocFail)[k]? := by
  have eoff : bigOffAllocFail = 29 := rfl
  simp only [bigTemplate]
  rw [List.getElem?_append_right (l₁ := bigBranchSegT bigOffBranch),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree1),
    List.getElem?_append_left (l₁ := bigAllocFailSegT bigOffAllocFail)]
  · congr 1 <;> simp only [bigBranchSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigQuarantineSegT_length, bigEraseSegT_length,
      bigPersistSegT_length, bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length,
      bigShareSegT_length, bigCtEqSegT_length, bigReleasedSegT_length, bigHashSegT_length,
      bigMacSegT_length, bigFenceSegT_length, bigLockSegT_length, bigMarkSegT_length,
      bigAssertSegT_length, bigSwitchSegT_length, bigAuthSegT_length, bigTailSegT_length, eoff] <;>
      omega
  all_goals simp only [bigBranchSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
    bigAccessSegT_length, bigSwapSegT_length, bigQuarantineSegT_length, bigEraseSegT_length,
    bigPersistSegT_length, bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length,
    bigShareSegT_length, bigCtEqSegT_length, bigReleasedSegT_length, bigHashSegT_length,
    bigMacSegT_length, bigFenceSegT_length, bigLockSegT_length, bigMarkSegT_length,
    bigAssertSegT_length, bigSwitchSegT_length, bigAuthSegT_length, bigTailSegT_length, eoff] <;>
    omega

/-- Slice of the `Access` segment. -/
theorem big_slice_access (k : Nat) (hk : k < 22) :
    bigTemplate[bigOffAccess + k]? = (bigAccessSegT bigOffAccess)[k]? := by
  have eoff : bigOffAccess = 34 := rfl
  simp only [bigTemplate]
  rw [List.getElem?_append_right (l₁ := bigBranchSegT bigOffBranch),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree1),
    List.getElem?_append_right (l₁ := bigAllocFailSegT bigOffAllocFail),
    List.getElem?_append_left (l₁ := bigAccessSegT bigOffAccess)]
  · congr 1 <;> simp only [bigBranchSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigQuarantineSegT_length, bigEraseSegT_length,
      bigPersistSegT_length, bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length,
      bigShareSegT_length, bigCtEqSegT_length, bigReleasedSegT_length, bigHashSegT_length,
      bigMacSegT_length, bigFenceSegT_length, bigLockSegT_length, bigMarkSegT_length,
      bigAssertSegT_length, bigSwitchSegT_length, bigAuthSegT_length, bigTailSegT_length, eoff] <;>
      omega
  all_goals simp only [bigBranchSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
    bigAccessSegT_length, bigSwapSegT_length, bigQuarantineSegT_length, bigEraseSegT_length,
    bigPersistSegT_length, bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length,
    bigShareSegT_length, bigCtEqSegT_length, bigReleasedSegT_length, bigHashSegT_length,
    bigMacSegT_length, bigFenceSegT_length, bigLockSegT_length, bigMarkSegT_length,
    bigAssertSegT_length, bigSwitchSegT_length, bigAuthSegT_length, bigTailSegT_length, eoff] <;>
    omega

end Gabbro.Core.Goal.M1
