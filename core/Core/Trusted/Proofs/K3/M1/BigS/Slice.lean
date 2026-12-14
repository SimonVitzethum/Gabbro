module

public import Core.Trusted.Proofs.K3.M1.BigS.Template2

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Segment slices of `bigTemplate`: the entry at `bigOffX + k` is the entry `k` of segment `X`'s
  template, for `k` inside the segment. `bigTemplate` is the flattening of the segment list
  `bigSegList`; a slice is the generic middle-list slice after splitting the segment list at
  `X`, with the prefix length the numeral offset.
-/

/-- The slice of a middle list in an append chain: entry `off + k` of `pre ++ seg ++ post` is
    entry `k` of `seg`, when `pre` has length `off`. -/
theorem big_slice_of_pre {pre seg post : List (S.SInstr × Option S.SOp)} {off : Nat}
    (hpre : pre.length = off) {k : Nat} (hk : k < seg.length) :
    (pre ++ seg ++ post)[off + k]? = seg[k]? := by
  rw [List.getElem?_append, List.getElem?_append]
  simp only [hpre, Nat.add_sub_cancel_left]
  rw [if_neg (by omega), if_pos hk]

/-- The segment templates of `bigTemplate` in order. -/
def bigSegList : List (List (S.SInstr × Option S.SOp)) :=
  [bigBranchSegT bigOffBranch, bigAllocFreeSegT bigOffAllocFree1,
   bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess, bigSwapSegT bigOffSwap,
   bigAllocFreeSegT bigOffAllocFree2, bigQuarantineSegT bigOffQuarantine,
   bigEraseSegT bigOffErase, bigPersistSegT bigOffPersist, bigProtectSegT bigOffProtect,
   bigRevokeSegT bigOffRevoke, bigGrantSegT bigOffGrant, bigShareSegT bigOffShare,
   bigCtEqSegT bigOffCtEq, bigReleasedSegT bigOffReleased, bigHashSegT bigOffHash,
   bigMacSegT bigOffMac, bigFenceSegT bigOffFence, bigLockSegT bigOffLock,
   bigMarkSegT bigOffMark, bigAssertSegT bigOffAssert, bigSwitchSegT bigOffSwitch,
   bigAuthSegT bigOffAuth, bigTailSegT bigOffTail]

/-- `bigTemplate` is the flattening of its segment list. -/
theorem bigTemplate_eq_flatten : bigTemplate = bigSegList.flatten := by
  simp only [bigTemplate, bigSegList, List.flatten_cons, List.append_nil]

/-- Slice of the `Branch` segment. -/
theorem big_slice_branch (k : Nat) (hk : k < 12) :
    bigTemplate[bigOffBranch + k]? = (bigBranchSegT bigOffBranch)[k]? := by
  have hpre : (List.flatten ([] : List (List (S.SInstr × Option S.SOp)))).length =
      bigOffBranch := by
    simp only [List.length_flatten, List.map_nil, List.sum_nil, bigOffBranch]
  rw [bigTemplate_eq_flatten]
  exact big_slice_of_pre hpre (by rw [bigBranchSegT_length]; exact hk)

/-- Slice of the first `AllocFree` segment. -/
theorem big_slice_allocFree1 (k : Nat) (hk : k < 17) :
    bigTemplate[bigOffAllocFree1 + k]? = (bigAllocFreeSegT bigOffAllocFree1)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch].flatten).length = bigOffAllocFree1 := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigOffAllocFree1] <;> omega
  rw [bigTemplate_eq_flatten]
  exact big_slice_of_pre hpre (by rw [bigAllocFreeSegT_length]; exact hk)

/-- Slice of the `AllocFail` segment. -/
theorem big_slice_allocFail (k : Nat) (hk : k < 5) :
    bigTemplate[bigOffAllocFail + k]? = (bigAllocFailSegT bigOffAllocFail)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigAllocFreeSegT bigOffAllocFree1].flatten).length =
      bigOffAllocFail := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigAllocFreeSegT_length, bigOffAllocFail] <;> omega
  rw [bigTemplate_eq_flatten]
  exact big_slice_of_pre hpre (by rw [bigAllocFailSegT_length]; exact hk)

/-- Slice of the `Access` segment. -/
theorem big_slice_access (k : Nat) (hk : k < 22) :
    bigTemplate[bigOffAccess + k]? = (bigAccessSegT bigOffAccess)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail].flatten).length = bigOffAccess := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length, bigOffAccess] <;>
      omega
  rw [bigTemplate_eq_flatten]
  exact big_slice_of_pre hpre (by rw [bigAccessSegT_length]; exact hk)

/-- Slice of the `Swap` segment. -/
theorem big_slice_swap (k : Nat) (hk : k < 25) :
    bigTemplate[bigOffSwap + k]? = (bigSwapSegT bigOffSwap)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess].flatten).length =
      bigOffSwap := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigOffSwap] <;> omega
  rw [bigTemplate_eq_flatten]
  exact big_slice_of_pre hpre (by rw [bigSwapSegT_length]; exact hk)

/-- Slice of the second `AllocFree` segment. -/
theorem big_slice_allocFree2 (k : Nat) (hk : k < 17) :
    bigTemplate[bigOffAllocFree2 + k]? = (bigAllocFreeSegT bigOffAllocFree2)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap].flatten).length = bigOffAllocFree2 := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigOffAllocFree2] <;> omega
  rw [bigTemplate_eq_flatten]
  exact big_slice_of_pre hpre (by rw [bigAllocFreeSegT_length]; exact hk)

/-- Slice of the `Quarantine` segment. -/
theorem big_slice_quarantine (k : Nat) (hk : k < 21) :
    bigTemplate[bigOffQuarantine + k]? = (bigQuarantineSegT bigOffQuarantine)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2].flatten).length =
      bigOffQuarantine := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length, bigOffQuarantine] <;>
      omega
  rw [bigTemplate_eq_flatten]
  exact big_slice_of_pre hpre (by rw [bigQuarantineSegT_length]; exact hk)

/-- Slice of the `Erase` segment. -/
theorem big_slice_erase (k : Nat) (hk : k < 20) :
    bigTemplate[bigOffErase + k]? = (bigEraseSegT bigOffErase)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2,
      bigQuarantineSegT bigOffQuarantine].flatten).length = bigOffErase := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length,
      bigQuarantineSegT_length, bigOffErase] <;> omega
  rw [bigTemplate_eq_flatten]
  exact big_slice_of_pre hpre (by rw [bigEraseSegT_length]; exact hk)

/-- Slice of the `Persist` segment. -/
theorem big_slice_persist (k : Nat) (hk : k < 21) :
    bigTemplate[bigOffPersist + k]? = (bigPersistSegT bigOffPersist)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2,
      bigQuarantineSegT bigOffQuarantine, bigEraseSegT bigOffErase].flatten).length =
      bigOffPersist := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length,
      bigQuarantineSegT_length, bigEraseSegT_length, bigOffPersist] <;> omega
  rw [bigTemplate_eq_flatten]
  exact big_slice_of_pre hpre (by rw [bigPersistSegT_length]; exact hk)

/-- Slice of the `Protect` segment. -/
theorem big_slice_protect (k : Nat) (hk : k < 21) :
    bigTemplate[bigOffProtect + k]? = (bigProtectSegT bigOffProtect)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2,
      bigQuarantineSegT bigOffQuarantine, bigEraseSegT bigOffErase,
      bigPersistSegT bigOffPersist].flatten).length = bigOffProtect := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length,
      bigQuarantineSegT_length, bigEraseSegT_length, bigPersistSegT_length, bigOffProtect] <;>
      omega
  rw [bigTemplate_eq_flatten]
  exact big_slice_of_pre hpre (by rw [bigProtectSegT_length]; exact hk)

/-- Slice of the `Revoke` segment. -/
theorem big_slice_revoke (k : Nat) (hk : k < 24) :
    bigTemplate[bigOffRevoke + k]? = (bigRevokeSegT bigOffRevoke)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2,
      bigQuarantineSegT bigOffQuarantine, bigEraseSegT bigOffErase,
      bigPersistSegT bigOffPersist, bigProtectSegT bigOffProtect].flatten).length =
      bigOffRevoke := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length,
      bigQuarantineSegT_length, bigEraseSegT_length, bigPersistSegT_length,
      bigProtectSegT_length, bigOffRevoke] <;> omega
  rw [bigTemplate_eq_flatten]
  exact big_slice_of_pre hpre (by rw [bigRevokeSegT_length]; exact hk)

/-- Slice of the `Grant` segment. -/
theorem big_slice_grant (k : Nat) (hk : k < 24) :
    bigTemplate[bigOffGrant + k]? = (bigGrantSegT bigOffGrant)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2,
      bigQuarantineSegT bigOffQuarantine, bigEraseSegT bigOffErase,
      bigPersistSegT bigOffPersist, bigProtectSegT bigOffProtect,
      bigRevokeSegT bigOffRevoke].flatten).length = bigOffGrant := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length,
      bigQuarantineSegT_length, bigEraseSegT_length, bigPersistSegT_length,
      bigProtectSegT_length, bigRevokeSegT_length, bigOffGrant] <;> omega
  rw [bigTemplate_eq_flatten]
  exact big_slice_of_pre hpre (by rw [bigGrantSegT_length]; exact hk)

end Gabbro.Core.Goal.M1
