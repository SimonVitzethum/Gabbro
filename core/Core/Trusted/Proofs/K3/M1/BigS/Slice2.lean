module

public import Core.Trusted.Proofs.K3.M1.BigS.Slice

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Segment slices of `bigTemplate` for the segments `Swap` through `CtEq`; see `Slice.lean` for
  the proof pattern.
-/

/-- Slice of the `Swap` segment. -/
theorem big_slice_swap (k : Nat) (hk : k < 25) :
    bigTemplate[bigOffSwap + k]? = (bigSwapSegT bigOffSwap)[k]? := by
  have eoff : bigOffSwap = 56 := rfl
  simp only [bigTemplate]
  erw [List.getElem?_append_right (l₁ := bigBranchSegT bigOffBranch),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree1),
    List.getElem?_append_right (l₁ := bigAllocFailSegT bigOffAllocFail),
    List.getElem?_append_right (l₁ := bigAccessSegT bigOffAccess),
    List.getElem?_append_left (l₁ := bigSwapSegT bigOffSwap)]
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

/-- Slice of the second `AllocFree` segment. -/
theorem big_slice_allocFree2 (k : Nat) (hk : k < 17) :
    bigTemplate[bigOffAllocFree2 + k]? = (bigAllocFreeSegT bigOffAllocFree2)[k]? := by
  have eoff : bigOffAllocFree2 = 81 := rfl
  simp only [bigTemplate]
  erw [List.getElem?_append_right (l₁ := bigBranchSegT bigOffBranch),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree1),
    List.getElem?_append_right (l₁ := bigAllocFailSegT bigOffAllocFail),
    List.getElem?_append_right (l₁ := bigAccessSegT bigOffAccess),
    List.getElem?_append_right (l₁ := bigSwapSegT bigOffSwap),
    List.getElem?_append_left (l₁ := bigAllocFreeSegT bigOffAllocFree2)]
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

/-- Slice of the `Quarantine` segment. -/
theorem big_slice_quarantine (k : Nat) (hk : k < 21) :
    bigTemplate[bigOffQuarantine + k]? = (bigQuarantineSegT bigOffQuarantine)[k]? := by
  have eoff : bigOffQuarantine = 98 := rfl
  simp only [bigTemplate]
  erw [List.getElem?_append_right (l₁ := bigBranchSegT bigOffBranch),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree1),
    List.getElem?_append_right (l₁ := bigAllocFailSegT bigOffAllocFail),
    List.getElem?_append_right (l₁ := bigAccessSegT bigOffAccess),
    List.getElem?_append_right (l₁ := bigSwapSegT bigOffSwap),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree2),
    List.getElem?_append_left (l₁ := bigQuarantineSegT bigOffQuarantine)]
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

/-- Slice of the `Erase` segment. -/
theorem big_slice_erase (k : Nat) (hk : k < 20) :
    bigTemplate[bigOffErase + k]? = (bigEraseSegT bigOffErase)[k]? := by
  have eoff : bigOffErase = 119 := rfl
  simp only [bigTemplate]
  erw [List.getElem?_append_right (l₁ := bigBranchSegT bigOffBranch),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree1),
    List.getElem?_append_right (l₁ := bigAllocFailSegT bigOffAllocFail),
    List.getElem?_append_right (l₁ := bigAccessSegT bigOffAccess),
    List.getElem?_append_right (l₁ := bigSwapSegT bigOffSwap),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree2),
    List.getElem?_append_right (l₁ := bigQuarantineSegT bigOffQuarantine),
    List.getElem?_append_left (l₁ := bigEraseSegT bigOffErase)]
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

/-- Slice of the `Persist` segment. -/
theorem big_slice_persist (k : Nat) (hk : k < 21) :
    bigTemplate[bigOffPersist + k]? = (bigPersistSegT bigOffPersist)[k]? := by
  have eoff : bigOffPersist = 139 := rfl
  simp only [bigTemplate]
  erw [List.getElem?_append_right (l₁ := bigBranchSegT bigOffBranch),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree1),
    List.getElem?_append_right (l₁ := bigAllocFailSegT bigOffAllocFail),
    List.getElem?_append_right (l₁ := bigAccessSegT bigOffAccess),
    List.getElem?_append_right (l₁ := bigSwapSegT bigOffSwap),
    List.getElem?_append_right (l₁ := bigAllocFreeSegT bigOffAllocFree2),
    List.getElem?_append_right (l₁ := bigQuarantineSegT bigOffQuarantine),
    List.getElem?_append_right (l₁ := bigEraseSegT bigOffErase),
    List.getElem?_append_left (l₁ := bigPersistSegT bigOffPersist)]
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

/-- Slice of the `Protect` segment. -/
theorem big_slice_protect (k : Nat) (hk : k < 21) :
    bigTemplate[bigOffProtect + k]? = (bigProtectSegT bigOffProtect)[k]? := by
  have eoff : bigOffProtect = 160 := rfl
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
    List.getElem?_append_left (l₁ := bigProtectSegT bigOffProtect)]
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

/-- Slice of the `Revoke` segment. -/
theorem big_slice_revoke (k : Nat) (hk : k < 24) :
    bigTemplate[bigOffRevoke + k]? = (bigRevokeSegT bigOffRevoke)[k]? := by
  have eoff : bigOffRevoke = 181 := rfl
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
    List.getElem?_append_left (l₁ := bigRevokeSegT bigOffRevoke)]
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

/-- Slice of the `Grant` segment. -/
theorem big_slice_grant (k : Nat) (hk : k < 24) :
    bigTemplate[bigOffGrant + k]? = (bigGrantSegT bigOffGrant)[k]? := by
  have eoff : bigOffGrant = 205 := rfl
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
    List.getElem?_append_left (l₁ := bigGrantSegT bigOffGrant)]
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

/-- Slice of the `Share` segment. -/
theorem big_slice_share (k : Nat) (hk : k < 19) :
    bigTemplate[bigOffShare + k]? = (bigShareSegT bigOffShare)[k]? := by
  have eoff : bigOffShare = 229 := rfl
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
    List.getElem?_append_left (l₁ := bigShareSegT bigOffShare)]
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

/-- Slice of the `CtEq` segment. -/
theorem big_slice_ctEq (k : Nat) (hk : k < 65) :
    bigTemplate[bigOffCtEq + k]? = (bigCtEqSegT bigOffCtEq)[k]? := by
  have eoff : bigOffCtEq = 248 := rfl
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
    List.getElem?_append_left (l₁ := bigCtEqSegT bigOffCtEq)]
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
