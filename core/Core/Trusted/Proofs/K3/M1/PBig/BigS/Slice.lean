module

public import Core.Trusted.Proofs.K3.M1.PBig.BigS.Template2

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Segment slices of `bigTemplate`: the entry at `bigOffX + k` is the entry `k` of segment `X`'s
  template, for `k` inside the segment. `bigTemplate` is the flattening of `bigSegList`; a slice
  splits the segment list at `X` and applies the generic middle slice, the prefix length being
  the numeral offset.
-/

/-- The slice of a middle list in a flattened segment list: entry `off + k` of
    `(pre ++ seg :: post).flatten` is entry `k` of `seg`, when `pre.flatten` has length `off`. -/
theorem big_slice_flatten {pre post : List (List (S.SInstr × Option S.SOp))}
    {seg : List (S.SInstr × Option S.SOp)} {off : Nat}
    (hpre : pre.flatten.length = off) {k : Nat} (hk : k < seg.length) :
    (pre ++ seg :: post).flatten[off + k]? = seg[k]? := by
  rw [List.flatten_append, List.flatten_cons, List.getElem?_append_right (by omega),
    List.getElem?_append_left (l₁ := seg) (by omega)]
  congr 1
  omega

/-- Slice of the `Branch` segment. -/
theorem big_slice_branch (k : Nat) (hk : k < 12) :
    bigTemplate[bigOffBranch + k]? = (bigBranchSegT bigOffBranch)[k]? := by
  have hpre : (List.flatten ([] : List (List (S.SInstr × Option S.SOp)))).length =
      bigOffBranch := by
    simp only [List.length_flatten, List.map_nil, List.sum_nil, bigOffBranch]
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigBranchSegT_length]; exact hk)

/-- Slice of the `CryptoWrap` segment. -/
theorem big_slice_cryptoWrap (k : Nat) (hk : k < 56) :
    bigTemplate[bigOffCryptoWrap + k]? = (bigCryptoWrapSegT bigOffCryptoWrap)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch].flatten).length = bigOffCryptoWrap := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigOffCryptoWrap] <;> omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigCryptoWrapSegT_length]; exact hk)

/-- Slice of the first `AllocFree` segment. -/
theorem big_slice_allocFree1 (k : Nat) (hk : k < 18) :
    bigTemplate[bigOffAllocFree1 + k]? = (bigAllocFreeSegT bigOffAllocFree1)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap].flatten).length = bigOffAllocFree1 := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigCryptoWrapSegT_length, bigOffAllocFree1] <;> omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigAllocFreeSegT_length]; exact hk)

/-- Slice of the `AllocFail` segment. -/
theorem big_slice_allocFail (k : Nat) (hk : k < 5) :
    bigTemplate[bigOffAllocFail + k]? = (bigAllocFailSegT bigOffAllocFail)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap,
      bigAllocFreeSegT bigOffAllocFree1].flatten).length =
      bigOffAllocFail := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigCryptoWrapSegT_length, bigAllocFreeSegT_length, bigOffAllocFail] <;> omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigAllocFailSegT_length]; exact hk)

/-- Slice of the `Access` segment. -/
theorem big_slice_access (k : Nat) (hk : k < 23) :
    bigTemplate[bigOffAccess + k]? = (bigAccessSegT bigOffAccess)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail].flatten).length = bigOffAccess := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigCryptoWrapSegT_length, bigAllocFreeSegT_length,
      bigAllocFailSegT_length, bigOffAccess] <;>
      omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigAccessSegT_length]; exact hk)

/-- Slice of the `Swap` segment. -/
theorem big_slice_swap (k : Nat) (hk : k < 26) :
    bigTemplate[bigOffSwap + k]? = (bigSwapSegT bigOffSwap)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess].flatten).length =
      bigOffSwap := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigCryptoWrapSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigOffSwap] <;> omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigSwapSegT_length]; exact hk)

/-- Slice of the second `AllocFree` segment. -/
theorem big_slice_allocFree2 (k : Nat) (hk : k < 18) :
    bigTemplate[bigOffAllocFree2 + k]? = (bigAllocFreeSegT bigOffAllocFree2)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap].flatten).length = bigOffAllocFree2 := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigCryptoWrapSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigOffAllocFree2] <;> omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigAllocFreeSegT_length]; exact hk)

/-- Slice of the `Quarantine` segment. -/
theorem big_slice_quarantine (k : Nat) (hk : k < 21) :
    bigTemplate[bigOffQuarantine + k]? = (bigQuarantineSegT bigOffQuarantine)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2].flatten).length =
      bigOffQuarantine := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigCryptoWrapSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length, bigOffQuarantine] <;>
      omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigQuarantineSegT_length]; exact hk)

/-- Slice of the `Erase` segment. -/
theorem big_slice_erase (k : Nat) (hk : k < 21) :
    bigTemplate[bigOffErase + k]? = (bigEraseSegT bigOffErase)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2,
      bigQuarantineSegT bigOffQuarantine].flatten).length = bigOffErase := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigCryptoWrapSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length,
      bigQuarantineSegT_length, bigOffErase] <;> omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigEraseSegT_length]; exact hk)

/-- Slice of the `Persist` segment. -/
theorem big_slice_persist (k : Nat) (hk : k < 22) :
    bigTemplate[bigOffPersist + k]? = (bigPersistSegT bigOffPersist)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2,
      bigQuarantineSegT bigOffQuarantine, bigEraseSegT bigOffErase].flatten).length =
      bigOffPersist := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigCryptoWrapSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length,
      bigQuarantineSegT_length, bigEraseSegT_length, bigOffPersist] <;> omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigPersistSegT_length]; exact hk)

/-- Slice of the `Protect` segment. -/
theorem big_slice_protect (k : Nat) (hk : k < 21) :
    bigTemplate[bigOffProtect + k]? = (bigProtectSegT bigOffProtect)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2,
      bigQuarantineSegT bigOffQuarantine, bigEraseSegT bigOffErase,
      bigPersistSegT bigOffPersist].flatten).length = bigOffProtect := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigCryptoWrapSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length,
      bigQuarantineSegT_length, bigEraseSegT_length, bigPersistSegT_length, bigOffProtect] <;>
      omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigProtectSegT_length]; exact hk)

/-- Slice of the `Revoke` segment. -/
theorem big_slice_revoke (k : Nat) (hk : k < 24) :
    bigTemplate[bigOffRevoke + k]? = (bigRevokeSegT bigOffRevoke)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2,
      bigQuarantineSegT bigOffQuarantine, bigEraseSegT bigOffErase,
      bigPersistSegT bigOffPersist, bigProtectSegT bigOffProtect].flatten).length =
      bigOffRevoke := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigCryptoWrapSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length,
      bigQuarantineSegT_length, bigEraseSegT_length, bigPersistSegT_length,
      bigProtectSegT_length, bigOffRevoke] <;> omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigRevokeSegT_length]; exact hk)

/-- Slice of the `Grant` segment. -/
theorem big_slice_grant (k : Nat) (hk : k < 21) :
    bigTemplate[bigOffGrant + k]? = (bigGrantSegT bigOffGrant)[k]? := by
  have hpre : ([bigBranchSegT bigOffBranch, bigCryptoWrapSegT bigOffCryptoWrap, bigAllocFreeSegT bigOffAllocFree1,
      bigAllocFailSegT bigOffAllocFail, bigAccessSegT bigOffAccess,
      bigSwapSegT bigOffSwap, bigAllocFreeSegT bigOffAllocFree2,
      bigQuarantineSegT bigOffQuarantine, bigEraseSegT bigOffErase,
      bigPersistSegT bigOffPersist, bigProtectSegT bigOffProtect,
      bigRevokeSegT bigOffRevoke].flatten).length = bigOffGrant := by
    simp only [List.length_flatten, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      bigBranchSegT_length, bigCryptoWrapSegT_length, bigAllocFreeSegT_length, bigAllocFailSegT_length,
      bigAccessSegT_length, bigSwapSegT_length, bigAllocFreeSegT_length,
      bigQuarantineSegT_length, bigEraseSegT_length, bigPersistSegT_length,
      bigProtectSegT_length, bigRevokeSegT_length, bigOffGrant] <;> omega
  simp only [bigTemplate]
  exact big_slice_flatten hpre (by rw [bigGrantSegT_length]; exact hk)

end Gabbro.Core.Goal.M1
