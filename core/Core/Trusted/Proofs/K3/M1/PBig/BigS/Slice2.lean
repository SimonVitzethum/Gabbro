module

public import Core.Trusted.Proofs.K3.M1.PBig.BigS.Slice

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Segment slices of `bigTemplate` for the segments `Share` through `Tail`; see `Slice.lean`.
-/

/-- Slice of the `Share` segment. -/
theorem big_slice_share (k : Nat) (hk : k < 24) :
    bigTemplate[bigOffShare + k]? = (bigShareSegT bigOffShare)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2,
      bigQuarantineSegT bigOffQuarantine, bigEraseSegT bigOffErase,
      bigPersistSegT bigOffPersist, bigProtectSegT bigOffProtect,
      bigRevokeSegT bigOffRevoke, bigGrantSegT bigOffGrant].flatten).length =
      bigOffShare := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigCryptoWrapSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length,
      bigQuarantineSegT_length, bigEraseSegT_length, bigPersistSegT_length,
      bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length, bigOffShare] <;> omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigShareSegT_length]; exact hk)

/-- Slice of the `CtEq` segment. -/
theorem big_slice_ctEq (k : Nat) (hk : k < 65) :
    bigTemplate[bigOffCtEq + k]? = (bigCtEqSegT bigOffCtEq)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2,
      bigQuarantineSegT bigOffQuarantine, bigEraseSegT bigOffErase,
      bigPersistSegT bigOffPersist, bigProtectSegT bigOffProtect,
      bigRevokeSegT bigOffRevoke, bigGrantSegT bigOffGrant,
      bigShareSegT bigOffShare].flatten).length = bigOffCtEq := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigCryptoWrapSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length,
      bigQuarantineSegT_length, bigEraseSegT_length, bigPersistSegT_length,
      bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length,
      bigShareSegT_length, bigOffCtEq] <;> omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigCtEqSegT_length]; exact hk)

/-- Slice of the `Released` segment. -/
theorem big_slice_released (k : Nat) (hk : k < 7) :
    bigTemplate[bigOffReleased + k]? = (bigReleasedSegT bigOffReleased)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2,
      bigQuarantineSegT bigOffQuarantine, bigEraseSegT bigOffErase,
      bigPersistSegT bigOffPersist, bigProtectSegT bigOffProtect,
      bigRevokeSegT bigOffRevoke, bigGrantSegT bigOffGrant,
      bigShareSegT bigOffShare, bigCtEqSegT bigOffCtEq].flatten).length =
      bigOffReleased := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigCryptoWrapSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length,
      bigQuarantineSegT_length, bigEraseSegT_length, bigPersistSegT_length,
      bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length,
      bigShareSegT_length, bigCtEqSegT_length, bigOffReleased] <;> omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigReleasedSegT_length]; exact hk)

/-- Slice of the `Hash` segment. -/
theorem big_slice_hash (k : Nat) (hk : k < 3) :
    bigTemplate[bigOffHash + k]? = (bigHashSegT bigOffHash)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2,
      bigQuarantineSegT bigOffQuarantine, bigEraseSegT bigOffErase,
      bigPersistSegT bigOffPersist, bigProtectSegT bigOffProtect,
      bigRevokeSegT bigOffRevoke, bigGrantSegT bigOffGrant,
      bigShareSegT bigOffShare, bigCtEqSegT bigOffCtEq,
      bigReleasedSegT bigOffReleased].flatten).length = bigOffHash := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigCryptoWrapSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length,
      bigQuarantineSegT_length, bigEraseSegT_length, bigPersistSegT_length,
      bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length,
      bigShareSegT_length, bigCtEqSegT_length, bigReleasedSegT_length, bigOffHash] <;> omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigHashSegT_length]; exact hk)

/-- Slice of the `Mac` segment. -/
theorem big_slice_mac (k : Nat) (hk : k < 20) :
    bigTemplate[bigOffMac + k]? = (bigMacSegT bigOffMac)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2,
      bigQuarantineSegT bigOffQuarantine, bigEraseSegT bigOffErase,
      bigPersistSegT bigOffPersist, bigProtectSegT bigOffProtect,
      bigRevokeSegT bigOffRevoke, bigGrantSegT bigOffGrant,
      bigShareSegT bigOffShare, bigCtEqSegT bigOffCtEq,
      bigReleasedSegT bigOffReleased, bigHashSegT bigOffHash].flatten).length =
      bigOffMac := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigCryptoWrapSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length,
      bigQuarantineSegT_length, bigEraseSegT_length, bigPersistSegT_length,
      bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length,
      bigShareSegT_length, bigCtEqSegT_length, bigReleasedSegT_length,
      bigHashSegT_length, bigOffMac] <;> omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigMacSegT_length]; exact hk)

/-- Slice of the `Fence` segment. -/
theorem big_slice_fence (k : Nat) (hk : k < 1) :
    bigTemplate[bigOffFence + k]? = (bigFenceSegT bigOffFence)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2,
      bigQuarantineSegT bigOffQuarantine, bigEraseSegT bigOffErase,
      bigPersistSegT bigOffPersist, bigProtectSegT bigOffProtect,
      bigRevokeSegT bigOffRevoke, bigGrantSegT bigOffGrant,
      bigShareSegT bigOffShare, bigCtEqSegT bigOffCtEq,
      bigReleasedSegT bigOffReleased, bigHashSegT bigOffHash,
      bigMacSegT bigOffMac].flatten).length = bigOffFence := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigCryptoWrapSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length,
      bigQuarantineSegT_length, bigEraseSegT_length, bigPersistSegT_length,
      bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length,
      bigShareSegT_length, bigCtEqSegT_length, bigReleasedSegT_length,
      bigHashSegT_length, bigMacSegT_length, bigOffFence] <;> omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigFenceSegT_length]; exact hk)

/-- Slice of the `Lock` segment. -/
theorem big_slice_lock (k : Nat) (hk : k < 3) :
    bigTemplate[bigOffLock + k]? = (bigLockSegT bigOffLock)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2,
      bigQuarantineSegT bigOffQuarantine, bigEraseSegT bigOffErase,
      bigPersistSegT bigOffPersist, bigProtectSegT bigOffProtect,
      bigRevokeSegT bigOffRevoke, bigGrantSegT bigOffGrant,
      bigShareSegT bigOffShare, bigCtEqSegT bigOffCtEq,
      bigReleasedSegT bigOffReleased, bigHashSegT bigOffHash,
      bigMacSegT bigOffMac, bigFenceSegT bigOffFence].flatten).length = bigOffLock := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigCryptoWrapSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length,
      bigQuarantineSegT_length, bigEraseSegT_length, bigPersistSegT_length,
      bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length,
      bigShareSegT_length, bigCtEqSegT_length, bigReleasedSegT_length,
      bigHashSegT_length, bigMacSegT_length, bigFenceSegT_length, bigOffLock] <;> omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigLockSegT_length]; exact hk)

/-- Slice of the `Mark` segment. -/
theorem big_slice_mark (k : Nat) (hk : k < 2) :
    bigTemplate[bigOffMark + k]? = (bigMarkSegT bigOffMark)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2,
      bigQuarantineSegT bigOffQuarantine, bigEraseSegT bigOffErase,
      bigPersistSegT bigOffPersist, bigProtectSegT bigOffProtect,
      bigRevokeSegT bigOffRevoke, bigGrantSegT bigOffGrant,
      bigShareSegT bigOffShare, bigCtEqSegT bigOffCtEq,
      bigReleasedSegT bigOffReleased, bigHashSegT bigOffHash,
      bigMacSegT bigOffMac, bigFenceSegT bigOffFence,
      bigLockSegT bigOffLock].flatten).length = bigOffMark := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigCryptoWrapSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length,
      bigQuarantineSegT_length, bigEraseSegT_length, bigPersistSegT_length,
      bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length,
      bigShareSegT_length, bigCtEqSegT_length, bigReleasedSegT_length,
      bigHashSegT_length, bigMacSegT_length, bigFenceSegT_length,
      bigLockSegT_length, bigOffMark] <;> omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigMarkSegT_length]; exact hk)

/-- Slice of the `Assert` segment. -/
theorem big_slice_assert (k : Nat) (hk : k < 2) :
    bigTemplate[bigOffAssert + k]? = (bigAssertSegT bigOffAssert)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2,
      bigQuarantineSegT bigOffQuarantine, bigEraseSegT bigOffErase,
      bigPersistSegT bigOffPersist, bigProtectSegT bigOffProtect,
      bigRevokeSegT bigOffRevoke, bigGrantSegT bigOffGrant,
      bigShareSegT bigOffShare, bigCtEqSegT bigOffCtEq,
      bigReleasedSegT bigOffReleased, bigHashSegT bigOffHash,
      bigMacSegT bigOffMac, bigFenceSegT bigOffFence,
      bigLockSegT bigOffLock, bigMarkSegT bigOffMark].flatten).length =
      bigOffAssert := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigCryptoWrapSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length,
      bigQuarantineSegT_length, bigEraseSegT_length, bigPersistSegT_length,
      bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length,
      bigShareSegT_length, bigCtEqSegT_length, bigReleasedSegT_length,
      bigHashSegT_length, bigMacSegT_length, bigFenceSegT_length,
      bigLockSegT_length, bigMarkSegT_length, bigOffAssert] <;> omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigAssertSegT_length]; exact hk)

/-- Slice of the `Switch` segment. -/
theorem big_slice_switch (k : Nat) (hk : k < 18) :
    bigTemplate[bigOffSwitch + k]? = (bigSwitchSegT bigOffSwitch)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2,
      bigQuarantineSegT bigOffQuarantine, bigEraseSegT bigOffErase,
      bigPersistSegT bigOffPersist, bigProtectSegT bigOffProtect,
      bigRevokeSegT bigOffRevoke, bigGrantSegT bigOffGrant,
      bigShareSegT bigOffShare, bigCtEqSegT bigOffCtEq,
      bigReleasedSegT bigOffReleased, bigHashSegT bigOffHash,
      bigMacSegT bigOffMac, bigFenceSegT bigOffFence,
      bigLockSegT bigOffLock, bigMarkSegT bigOffMark,
      bigAssertSegT bigOffAssert].flatten).length = bigOffSwitch := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigCryptoWrapSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length,
      bigQuarantineSegT_length, bigEraseSegT_length, bigPersistSegT_length,
      bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length,
      bigShareSegT_length, bigCtEqSegT_length, bigReleasedSegT_length,
      bigHashSegT_length, bigMacSegT_length, bigFenceSegT_length,
      bigLockSegT_length, bigMarkSegT_length, bigAssertSegT_length, bigOffSwitch] <;> omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigSwitchSegT_length]; exact hk)

/-- Slice of the `Auth` segment. -/
theorem big_slice_auth (k : Nat) (hk : k < 12) :
    bigTemplate[bigOffAuth + k]? = (bigAuthSegT bigOffAuth)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2,
      bigQuarantineSegT bigOffQuarantine, bigEraseSegT bigOffErase,
      bigPersistSegT bigOffPersist, bigProtectSegT bigOffProtect,
      bigRevokeSegT bigOffRevoke, bigGrantSegT bigOffGrant,
      bigShareSegT bigOffShare, bigCtEqSegT bigOffCtEq,
      bigReleasedSegT bigOffReleased, bigHashSegT bigOffHash,
      bigMacSegT bigOffMac, bigFenceSegT bigOffFence,
      bigLockSegT bigOffLock, bigMarkSegT bigOffMark,
      bigAssertSegT bigOffAssert, bigSwitchSegT bigOffSwitch].flatten).length =
      bigOffAuth := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigCryptoWrapSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length,
      bigQuarantineSegT_length, bigEraseSegT_length, bigPersistSegT_length,
      bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length,
      bigShareSegT_length, bigCtEqSegT_length, bigReleasedSegT_length,
      bigHashSegT_length, bigMacSegT_length, bigFenceSegT_length,
      bigLockSegT_length, bigMarkSegT_length, bigAssertSegT_length,
      bigSwitchSegT_length, bigOffAuth] <;> omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigAuthSegT_length]; exact hk)

/-- Slice of the `Tail` segment. -/
theorem big_slice_tail (k : Nat) (hk : k < 2) :
    bigTemplate[bigOffTail + k]? = (bigTailSegT bigOffTail)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2,
      bigQuarantineSegT bigOffQuarantine, bigEraseSegT bigOffErase,
      bigPersistSegT bigOffPersist, bigProtectSegT bigOffProtect,
      bigRevokeSegT bigOffRevoke, bigGrantSegT bigOffGrant,
      bigShareSegT bigOffShare, bigCtEqSegT bigOffCtEq,
      bigReleasedSegT bigOffReleased, bigHashSegT bigOffHash,
      bigMacSegT bigOffMac, bigFenceSegT bigOffFence,
      bigLockSegT bigOffLock, bigMarkSegT bigOffMark,
      bigAssertSegT bigOffAssert, bigSwitchSegT bigOffSwitch,
      bigAuthSegT bigOffAuth].flatten).length = bigOffTail := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigCryptoWrapSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length,
      bigQuarantineSegT_length, bigEraseSegT_length, bigPersistSegT_length,
      bigProtectSegT_length, bigRevokeSegT_length, bigGrantSegT_length,
      bigShareSegT_length, bigCtEqSegT_length, bigReleasedSegT_length,
      bigHashSegT_length, bigMacSegT_length, bigFenceSegT_length,
      bigLockSegT_length, bigMarkSegT_length, bigAssertSegT_length,
      bigSwitchSegT_length, bigAuthSegT_length, bigOffTail] <;> omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigTailSegT_length]; exact hk)

end Gabbro.Core.Goal.M1
