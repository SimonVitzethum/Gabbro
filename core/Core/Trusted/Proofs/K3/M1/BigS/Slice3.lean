module

public import Core.Trusted.Proofs.K3.M1.BigS.Slice2

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Segment slices of `bigTemplate` for the segments `Released` through `Tail`; see `Slice.lean`
  for the proof pattern.
-/

/-- Slice of the `Released` segment. -/
theorem big_slice_released (k : Nat) (hk : k < 7) :
    bigTemplate[bigOffReleased + k]? = (bigReleasedSegT bigOffReleased)[k]? := by
  have eoff : bigOffReleased = 313 := rfl
  simp only [bigTemplate]
  erw [List.getElem?_append_right (l₁ := bigBranchSegT bigOffBranch),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree1),
    List.getElem?_append_right (l₁ := bigAllocFailSegT bigOffAllocFail),
    List.getElem?_append_right (l₁ := bigAccessSegT bigOffAccess),
    List.getElem?_append_right (l₁ := bigSwapSegT bigOffSwap),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree2),
    List.getElem?_append_right (l₁ := bigQuarantineSegT bigOffQuarantine),
    List.getElem?_append_right (l₁ := bigEraseSegT bigOffErase),
    List.getElem?_append_right (l₁ := bigPersistSegT bigOffPersist),
    List.getElem?_append_right (l₁ := bigProtectSegT bigOffProtect),
    List.getElem?_append_right (l₁ := bigRevokeSegT bigOffRevoke),
    List.getElem?_append_right (l₁ := bigGrantSegT bigOffGrant),
    List.getElem?_append_right (l₁ := bigShareSegT bigOffShare),
    List.getElem?_append_right (l₁ := bigCtEqSegT bigOffCtEq),
    List.getElem?_append_left (l₁ := bigReleasedSegT bigOffReleased)]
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

/-- Slice of the `Hash` segment. -/
theorem big_slice_hash (k : Nat) (hk : k < 3) :
    bigTemplate[bigOffHash + k]? = (bigHashSegT bigOffHash)[k]? := by
  have eoff : bigOffHash = 320 := rfl
  simp only [bigTemplate]
  erw [List.getElem?_append_right (l₁ := bigBranchSegT bigOffBranch),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree1),
    List.getElem?_append_right (l₁ := bigAllocFailSegT bigOffAllocFail),
    List.getElem?_append_right (l₁ := bigAccessSegT bigOffAccess),
    List.getElem?_append_right (l₁ := bigSwapSegT bigOffSwap),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree2),
    List.getElem?_append_right (l₁ := bigQuarantineSegT bigOffQuarantine),
    List.getElem?_append_right (l₁ := bigEraseSegT bigOffErase),
    List.getElem?_append_right (l₁ := bigPersistSegT bigOffPersist),
    List.getElem?_append_right (l₁ := bigProtectSegT bigOffProtect),
    List.getElem?_append_right (l₁ := bigRevokeSegT bigOffRevoke),
    List.getElem?_append_right (l₁ := bigGrantSegT bigOffGrant),
    List.getElem?_append_right (l₁ := bigShareSegT bigOffShare),
    List.getElem?_append_right (l₁ := bigCtEqSegT bigOffCtEq),
    List.getElem?_append_right (l₁ := bigReleasedSegT bigOffReleased),
    List.getElem?_append_left (l₁ := bigHashSegT bigOffHash)]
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

/-- Slice of the `Mac` segment. -/
theorem big_slice_mac (k : Nat) (hk : k < 23) :
    bigTemplate[bigOffMac + k]? = (bigMacSegT bigOffMac)[k]? := by
  have eoff : bigOffMac = 323 := rfl
  simp only [bigTemplate]
  erw [List.getElem?_append_right (l₁ := bigBranchSegT bigOffBranch),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree1),
    List.getElem?_append_right (l₁ := bigAllocFailSegT bigOffAllocFail),
    List.getElem?_append_right (l₁ := bigAccessSegT bigOffAccess),
    List.getElem?_append_right (l₁ := bigSwapSegT bigOffSwap),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree2),
    List.getElem?_append_right (l₁ := bigQuarantineSegT bigOffQuarantine),
    List.getElem?_append_right (l₁ := bigEraseSegT bigOffErase),
    List.getElem?_append_right (l₁ := bigPersistSegT bigOffPersist),
    List.getElem?_append_right (l₁ := bigProtectSegT bigOffProtect),
    List.getElem?_append_right (l₁ := bigRevokeSegT bigOffRevoke),
    List.getElem?_append_right (l₁ := bigGrantSegT bigOffGrant),
    List.getElem?_append_right (l₁ := bigShareSegT bigOffShare),
    List.getElem?_append_right (l₁ := bigCtEqSegT bigOffCtEq),
    List.getElem?_append_right (l₁ := bigReleasedSegT bigOffReleased),
    List.getElem?_append_right (l₁ := bigHashSegT bigOffHash),
    List.getElem?_append_left (l₁ := bigMacSegT bigOffMac)]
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

/-- Slice of the `Fence` segment. -/
theorem big_slice_fence (k : Nat) (hk : k < 1) :
    bigTemplate[bigOffFence + k]? = (bigFenceSegT bigOffFence)[k]? := by
  have eoff : bigOffFence = 346 := rfl
  simp only [bigTemplate]
  erw [List.getElem?_append_right (l₁ := bigBranchSegT bigOffBranch),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree1),
    List.getElem?_append_right (l₁ := bigAllocFailSegT bigOffAllocFail),
    List.getElem?_append_right (l₁ := bigAccessSegT bigOffAccess),
    List.getElem?_append_right (l₁ := bigSwapSegT bigOffSwap),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree2),
    List.getElem?_append_right (l₁ := bigQuarantineSegT bigOffQuarantine),
    List.getElem?_append_right (l₁ := bigEraseSegT bigOffErase),
    List.getElem?_append_right (l₁ := bigPersistSegT bigOffPersist),
    List.getElem?_append_right (l₁ := bigProtectSegT bigOffProtect),
    List.getElem?_append_right (l₁ := bigRevokeSegT bigOffRevoke),
    List.getElem?_append_right (l₁ := bigGrantSegT bigOffGrant),
    List.getElem?_append_right (l₁ := bigShareSegT bigOffShare),
    List.getElem?_append_right (l₁ := bigCtEqSegT bigOffCtEq),
    List.getElem?_append_right (l₁ := bigReleasedSegT bigOffReleased),
    List.getElem?_append_right (l₁ := bigHashSegT bigOffHash),
    List.getElem?_append_right (l₁ := bigMacSegT bigOffMac),
    List.getElem?_append_left (l₁ := bigFenceSegT bigOffFence)]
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

/-- Slice of the `Lock` segment. -/
theorem big_slice_lock (k : Nat) (hk : k < 3) :
    bigTemplate[bigOffLock + k]? = (bigLockSegT bigOffLock)[k]? := by
  have eoff : bigOffLock = 347 := rfl
  simp only [bigTemplate]
  erw [List.getElem?_append_right (l₁ := bigBranchSegT bigOffBranch),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree1),
    List.getElem?_append_right (l₁ := bigAllocFailSegT bigOffAllocFail),
    List.getElem?_append_right (l₁ := bigAccessSegT bigOffAccess),
    List.getElem?_append_right (l₁ := bigSwapSegT bigOffSwap),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree2),
    List.getElem?_append_right (l₁ := bigQuarantineSegT bigOffQuarantine),
    List.getElem?_append_right (l₁ := bigEraseSegT bigOffErase),
    List.getElem?_append_right (l₁ := bigPersistSegT bigOffPersist),
    List.getElem?_append_right (l₁ := bigProtectSegT bigOffProtect),
    List.getElem?_append_right (l₁ := bigRevokeSegT bigOffRevoke),
    List.getElem?_append_right (l₁ := bigGrantSegT bigOffGrant),
    List.getElem?_append_right (l₁ := bigShareSegT bigOffShare),
    List.getElem?_append_right (l₁ := bigCtEqSegT bigOffCtEq),
    List.getElem?_append_right (l₁ := bigReleasedSegT bigOffReleased),
    List.getElem?_append_right (l₁ := bigHashSegT bigOffHash),
    List.getElem?_append_right (l₁ := bigMacSegT bigOffMac),
    List.getElem?_append_right (l₁ := bigFenceSegT bigOffFence),
    List.getElem?_append_left (l₁ := bigLockSegT bigOffLock)]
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

/-- Slice of the `Mark` segment. -/
theorem big_slice_mark (k : Nat) (hk : k < 2) :
    bigTemplate[bigOffMark + k]? = (bigMarkSegT bigOffMark)[k]? := by
  have eoff : bigOffMark = 350 := rfl
  simp only [bigTemplate]
  erw [List.getElem?_append_right (l₁ := bigBranchSegT bigOffBranch),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree1),
    List.getElem?_append_right (l₁ := bigAllocFailSegT bigOffAllocFail),
    List.getElem?_append_right (l₁ := bigAccessSegT bigOffAccess),
    List.getElem?_append_right (l₁ := bigSwapSegT bigOffSwap),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree2),
    List.getElem?_append_right (l₁ := bigQuarantineSegT bigOffQuarantine),
    List.getElem?_append_right (l₁ := bigEraseSegT bigOffErase),
    List.getElem?_append_right (l₁ := bigPersistSegT bigOffPersist),
    List.getElem?_append_right (l₁ := bigProtectSegT bigOffProtect),
    List.getElem?_append_right (l₁ := bigRevokeSegT bigOffRevoke),
    List.getElem?_append_right (l₁ := bigGrantSegT bigOffGrant),
    List.getElem?_append_right (l₁ := bigShareSegT bigOffShare),
    List.getElem?_append_right (l₁ := bigCtEqSegT bigOffCtEq),
    List.getElem?_append_right (l₁ := bigReleasedSegT bigOffReleased),
    List.getElem?_append_right (l₁ := bigHashSegT bigOffHash),
    List.getElem?_append_right (l₁ := bigMacSegT bigOffMac),
    List.getElem?_append_right (l₁ := bigFenceSegT bigOffFence),
    List.getElem?_append_right (l₁ := bigLockSegT bigOffLock),
    List.getElem?_append_left (l₁ := bigMarkSegT bigOffMark)]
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

/-- Slice of the `Assert` segment. -/
theorem big_slice_assert (k : Nat) (hk : k < 2) :
    bigTemplate[bigOffAssert + k]? = (bigAssertSegT bigOffAssert)[k]? := by
  have eoff : bigOffAssert = 352 := rfl
  simp only [bigTemplate]
  erw [List.getElem?_append_right (l₁ := bigBranchSegT bigOffBranch),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree1),
    List.getElem?_append_right (l₁ := bigAllocFailSegT bigOffAllocFail),
    List.getElem?_append_right (l₁ := bigAccessSegT bigOffAccess),
    List.getElem?_append_right (l₁ := bigSwapSegT bigOffSwap),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree2),
    List.getElem?_append_right (l₁ := bigQuarantineSegT bigOffQuarantine),
    List.getElem?_append_right (l₁ := bigEraseSegT bigOffErase),
    List.getElem?_append_right (l₁ := bigPersistSegT bigOffPersist),
    List.getElem?_append_right (l₁ := bigProtectSegT bigOffProtect),
    List.getElem?_append_right (l₁ := bigRevokeSegT bigOffRevoke),
    List.getElem?_append_right (l₁ := bigGrantSegT bigOffGrant),
    List.getElem?_append_right (l₁ := bigShareSegT bigOffShare),
    List.getElem?_append_right (l₁ := bigCtEqSegT bigOffCtEq),
    List.getElem?_append_right (l₁ := bigReleasedSegT bigOffReleased),
    List.getElem?_append_right (l₁ := bigHashSegT bigOffHash),
    List.getElem?_append_right (l₁ := bigMacSegT bigOffMac),
    List.getElem?_append_right (l₁ := bigFenceSegT bigOffFence),
    List.getElem?_append_right (l₁ := bigLockSegT bigOffLock),
    List.getElem?_append_right (l₁ := bigMarkSegT bigOffMark),
    List.getElem?_append_left (l₁ := bigAssertSegT bigOffAssert)]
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

/-- Slice of the `Switch` segment. -/
theorem big_slice_switch (k : Nat) (hk : k < 18) :
    bigTemplate[bigOffSwitch + k]? = (bigSwitchSegT bigOffSwitch)[k]? := by
  have eoff : bigOffSwitch = 354 := rfl
  simp only [bigTemplate]
  erw [List.getElem?_append_right (l₁ := bigBranchSegT bigOffBranch),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree1),
    List.getElem?_append_right (l₁ := bigAllocFailSegT bigOffAllocFail),
    List.getElem?_append_right (l₁ := bigAccessSegT bigOffAccess),
    List.getElem?_append_right (l₁ := bigSwapSegT bigOffSwap),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree2),
    List.getElem?_append_right (l₁ := bigQuarantineSegT bigOffQuarantine),
    List.getElem?_append_right (l₁ := bigEraseSegT bigOffErase),
    List.getElem?_append_right (l₁ := bigPersistSegT bigOffPersist),
    List.getElem?_append_right (l₁ := bigProtectSegT bigOffProtect),
    List.getElem?_append_right (l₁ := bigRevokeSegT bigOffRevoke),
    List.getElem?_append_right (l₁ := bigGrantSegT bigOffGrant),
    List.getElem?_append_right (l₁ := bigShareSegT bigOffShare),
    List.getElem?_append_right (l₁ := bigCtEqSegT bigOffCtEq),
    List.getElem?_append_right (l₁ := bigReleasedSegT bigOffReleased),
    List.getElem?_append_right (l₁ := bigHashSegT bigOffHash),
    List.getElem?_append_right (l₁ := bigMacSegT bigOffMac),
    List.getElem?_append_right (l₁ := bigFenceSegT bigOffFence),
    List.getElem?_append_right (l₁ := bigLockSegT bigOffLock),
    List.getElem?_append_right (l₁ := bigMarkSegT bigOffMark),
    List.getElem?_append_right (l₁ := bigAssertSegT bigOffAssert),
    List.getElem?_append_left (l₁ := bigSwitchSegT bigOffSwitch)]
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

/-- Slice of the `Auth` segment. -/
theorem big_slice_auth (k : Nat) (hk : k < 12) :
    bigTemplate[bigOffAuth + k]? = (bigAuthSegT bigOffAuth)[k]? := by
  have eoff : bigOffAuth = 372 := rfl
  simp only [bigTemplate]
  erw [List.getElem?_append_right (l₁ := bigBranchSegT bigOffBranch),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree1),
    List.getElem?_append_right (l₁ := bigAllocFailSegT bigOffAllocFail),
    List.getElem?_append_right (l₁ := bigAccessSegT bigOffAccess),
    List.getElem?_append_right (l₁ := bigSwapSegT bigOffSwap),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree2),
    List.getElem?_append_right (l₁ := bigQuarantineSegT bigOffQuarantine),
    List.getElem?_append_right (l₁ := bigEraseSegT bigOffErase),
    List.getElem?_append_right (l₁ := bigPersistSegT bigOffPersist),
    List.getElem?_append_right (l₁ := bigProtectSegT bigOffProtect),
    List.getElem?_append_right (l₁ := bigRevokeSegT bigOffRevoke),
    List.getElem?_append_right (l₁ := bigGrantSegT bigOffGrant),
    List.getElem?_append_right (l₁ := bigShareSegT bigOffShare),
    List.getElem?_append_right (l₁ := bigCtEqSegT bigOffCtEq),
    List.getElem?_append_right (l₁ := bigReleasedSegT bigOffReleased),
    List.getElem?_append_right (l₁ := bigHashSegT bigOffHash),
    List.getElem?_append_right (l₁ := bigMacSegT bigOffMac),
    List.getElem?_append_right (l₁ := bigFenceSegT bigOffFence),
    List.getElem?_append_right (l₁ := bigLockSegT bigOffLock),
    List.getElem?_append_right (l₁ := bigMarkSegT bigOffMark),
    List.getElem?_append_right (l₁ := bigAssertSegT bigOffAssert),
    List.getElem?_append_right (l₁ := bigSwitchSegT bigOffSwitch),
    List.getElem?_append_left (l₁ := bigAuthSegT bigOffAuth)]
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

/-- Slice of the `Tail` segment. -/
theorem big_slice_tail (k : Nat) (hk : k < 2) :
    bigTemplate[bigOffTail + k]? = (bigTailSegT bigOffTail)[k]? := by
  have eoff : bigOffTail = 384 := rfl
  simp only [bigTemplate]
  erw [List.getElem?_append_right (l₁ := bigBranchSegT bigOffBranch),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree1),
    List.getElem?_append_right (l₁ := bigAllocFailSegT bigOffAllocFail),
    List.getElem?_append_right (l₁ := bigAccessSegT bigOffAccess),
    List.getElem?_append_right (l₁ := bigSwapSegT bigOffSwap),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree2),
    List.getElem?_append_right (l₁ := bigQuarantineSegT bigOffQuarantine),
    List.getElem?_append_right (l₁ := bigEraseSegT bigOffErase),
    List.getElem?_append_right (l₁ := bigPersistSegT bigOffPersist),
    List.getElem?_append_right (l₁ := bigProtectSegT bigOffProtect),
    List.getElem?_append_right (l₁ := bigRevokeSegT bigOffRevoke),
    List.getElem?_append_right (l₁ := bigGrantSegT bigOffGrant),
    List.getElem?_append_right (l₁ := bigShareSegT bigOffShare),
    List.getElem?_append_right (l₁ := bigCtEqSegT bigOffCtEq),
    List.getElem?_append_right (l₁ := bigReleasedSegT bigOffReleased),
    List.getElem?_append_right (l₁ := bigHashSegT bigOffHash),
    List.getElem?_append_right (l₁ := bigMacSegT bigOffMac),
    List.getElem?_append_right (l₁ := bigFenceSegT bigOffFence),
    List.getElem?_append_right (l₁ := bigLockSegT bigOffLock),
    List.getElem?_append_right (l₁ := bigMarkSegT bigOffMark),
    List.getElem?_append_right (l₁ := bigAssertSegT bigOffAssert),
    List.getElem?_append_right (l₁ := bigSwitchSegT bigOffSwitch),
    List.getElem?_append_right (l₁ := bigAuthSegT bigOffAuth),
    List.getElem?_append_left (l₁ := bigTailSegT bigOffTail)]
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
