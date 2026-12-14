module

public import Core.Trusted.Proofs.K3.M1.Big.Code

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Segment index facts of `p_big` (assignment K3-W3), first part: the length of every
  segment and the form at every body index of the first nine segments, by peeling the
  appended segment lists from the front with `List.getElem?_append_right` and
  `List.getElem?_append_left`.
-/

/-- The length of `pBigBranchSeg`. -/
theorem pBigBranchSeg_length : pBigBranchSeg.length = 4 := by
  simp only [pBigBranchSeg, List.length_cons, List.length_nil]

/-- The length of `pBigCryptoWrapSeg`. -/
theorem pBigCryptoWrapSeg_length : pBigCryptoWrapSeg.length = 9 := by
  simp only [pBigCryptoWrapSeg, List.length_cons, List.length_nil]

/-- The length of `pBigAllocFreeSeg`. -/
theorem pBigAllocFreeSeg_length : pBigAllocFreeSeg.length = 3 := by
  simp only [pBigAllocFreeSeg, List.length_cons, List.length_nil]

/-- The length of `pBigAllocFailSeg`. -/
theorem pBigAllocFailSeg_length : pBigAllocFailSeg.length = 2 := by
  simp only [pBigAllocFailSeg, List.length_cons, List.length_nil]

/-- The length of `pBigAccessSeg`. -/
theorem pBigAccessSeg_length : pBigAccessSeg.length = 7 := by
  simp only [pBigAccessSeg, allocPairBody, List.length_cons, List.length_nil]

/-- The length of `pBigSwapSeg`. -/
theorem pBigSwapSeg_length : pBigSwapSeg.length = 7 := by
  simp only [pBigSwapSeg, allocPairBody, List.length_cons, List.length_nil]

/-- The length of `pBigQuarantineSeg`. -/
theorem pBigQuarantineSeg_length : pBigQuarantineSeg.length = 6 := by
  simp only [pBigQuarantineSeg, allocOpBody, List.length_cons, List.length_nil]

/-- The length of `pBigEraseSeg`. -/
theorem pBigEraseSeg_length : pBigEraseSeg.length = 7 := by
  simp only [pBigEraseSeg, allocPairBody, List.length_cons, List.length_nil]

/-- The length of `pBigPersistSeg`. -/
theorem pBigPersistSeg_length : pBigPersistSeg.length = 7 := by
  simp only [pBigPersistSeg, allocPairBody, List.length_cons, List.length_nil]

/-- The length of `pBigProtectSeg`. -/
theorem pBigProtectSeg_length : pBigProtectSeg.length = 6 := by
  simp only [pBigProtectSeg, allocOpBody, List.length_cons, List.length_nil]

/-- The length of `pBigRevokeSeg`. -/
theorem pBigRevokeSeg_length : pBigRevokeSeg.length = 6 := by
  simp only [pBigRevokeSeg, allocOpBody, List.length_cons, List.length_nil]

/-- The length of `pBigGrantSeg`. -/
theorem pBigGrantSeg_length : pBigGrantSeg.length = 4 := by
  simp only [pBigGrantSeg, List.length_cons, List.length_nil]

/-- The length of `pBigShareSeg`. -/
theorem pBigShareSeg_length : pBigShareSeg.length = 5 := by
  simp only [pBigShareSeg, List.length_cons, List.length_nil]

/-- The length of `pBigCtEqSeg`. -/
theorem pBigCtEqSeg_length : pBigCtEqSeg.length = 10 := by
  simp only [pBigCtEqSeg, List.length_cons, List.length_nil]

/-- The length of `pBigReleasedSeg`. -/
theorem pBigReleasedSeg_length : pBigReleasedSeg.length = 1 := by
  simp only [pBigReleasedSeg, List.length_cons, List.length_nil]

/-- The length of `pBigHashSeg`. -/
theorem pBigHashSeg_length : pBigHashSeg.length = 3 := by
  simp only [pBigHashSeg, List.length_cons, List.length_nil]

/-- The length of `pBigMacSeg`. -/
theorem pBigMacSeg_length : pBigMacSeg.length = 5 := by
  simp only [pBigMacSeg, List.length_cons, List.length_nil]

/-- The length of `pBigFenceSeg`. -/
theorem pBigFenceSeg_length : pBigFenceSeg.length = 1 := by
  simp only [pBigFenceSeg, List.length_cons, List.length_nil]

/-- The length of `pBigLockSeg`. -/
theorem pBigLockSeg_length : pBigLockSeg.length = 3 := by
  simp only [pBigLockSeg, List.length_cons, List.length_nil]

/-- The length of `pBigMarkSeg`. -/
theorem pBigMarkSeg_length : pBigMarkSeg.length = 2 := by
  simp only [pBigMarkSeg, List.length_cons, List.length_nil]

/-- The length of `pBigAssertSeg`. -/
theorem pBigAssertSeg_length : pBigAssertSeg.length = 2 := by
  simp only [pBigAssertSeg, List.length_cons, List.length_nil]

/-- The length of `pBigSwitchSeg`. -/
theorem pBigSwitchSeg_length : pBigSwitchSeg.length = 2 := by
  simp only [pBigSwitchSeg, List.length_cons, List.length_nil]

/-- The length of `pBigAuthSeg`. -/
theorem pBigAuthSeg_length : pBigAuthSeg.length = 4 := by
  simp only [pBigAuthSeg, List.length_cons, List.length_nil]

/-- The length of `pBigTailSeg`. -/
theorem pBigTailSeg_length : pBigTailSeg.length = 1 := by
  simp only [pBigTailSeg, List.length_cons, List.length_nil]

/-- The form of `p_big` at body index `0 + k` is the `k`-th form of its segment. -/
theorem pBigS_branch {k : Nat} (hk : k < 4) :
    pBigS[0 + k]? = pBigBranchSeg[k]? := by
  have h1 : pBigBranchSeg.length = 4 := pBigBranchSeg_length
  simp only [pBigS]
  rw [
    List.getElem?_append_left (by omega)]

/-- The form of `p_big` at body index `4 + k` is the `k`-th form of its segment. -/
theorem pBigS_cryptoWrap {k : Nat} (hk : k < 9) :
    pBigS[4 + k]? = pBigCryptoWrapSeg[k]? := by
  have h1 : pBigBranchSeg.length = 4 := pBigBranchSeg_length
  have h2 : pBigCryptoWrapSeg.length = 9 := pBigCryptoWrapSeg_length
  simp only [pBigS]
  rw [
    List.getElem?_append_right (by omega),
    List.getElem?_append_left (by omega)]
  congr 1
  omega

/-- The form of `p_big` at body index `13 + k` is the `k`-th form of its segment. -/
theorem pBigS_allocFree1 {k : Nat} (hk : k < 3) :
    pBigS[13 + k]? = pBigAllocFreeSeg[k]? := by
  have h1 : pBigBranchSeg.length = 4 := pBigBranchSeg_length
  have h2 : pBigCryptoWrapSeg.length = 9 := pBigCryptoWrapSeg_length
  have h3 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  simp only [pBigS]
  rw [
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_left (by omega)]
  congr 1
  omega

/-- The form of `p_big` at body index `16 + k` is the `k`-th form of its segment. -/
theorem pBigS_allocFail {k : Nat} (hk : k < 2) :
    pBigS[16 + k]? = pBigAllocFailSeg[k]? := by
  have h1 : pBigBranchSeg.length = 4 := pBigBranchSeg_length
  have h2 : pBigCryptoWrapSeg.length = 9 := pBigCryptoWrapSeg_length
  have h3 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h4 : pBigAllocFailSeg.length = 2 := pBigAllocFailSeg_length
  simp only [pBigS]
  rw [
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_left (by omega)]
  congr 1
  omega

/-- The form of `p_big` at body index `18 + k` is the `k`-th form of its segment. -/
theorem pBigS_access {k : Nat} (hk : k < 7) :
    pBigS[18 + k]? = pBigAccessSeg[k]? := by
  have h1 : pBigBranchSeg.length = 4 := pBigBranchSeg_length
  have h2 : pBigCryptoWrapSeg.length = 9 := pBigCryptoWrapSeg_length
  have h3 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h4 : pBigAllocFailSeg.length = 2 := pBigAllocFailSeg_length
  have h5 : pBigAccessSeg.length = 7 := pBigAccessSeg_length
  simp only [pBigS]
  rw [
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_left (by omega)]
  congr 1
  omega

/-- The form of `p_big` at body index `25 + k` is the `k`-th form of its segment. -/
theorem pBigS_swap {k : Nat} (hk : k < 7) :
    pBigS[25 + k]? = pBigSwapSeg[k]? := by
  have h1 : pBigBranchSeg.length = 4 := pBigBranchSeg_length
  have h2 : pBigCryptoWrapSeg.length = 9 := pBigCryptoWrapSeg_length
  have h3 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h4 : pBigAllocFailSeg.length = 2 := pBigAllocFailSeg_length
  have h5 : pBigAccessSeg.length = 7 := pBigAccessSeg_length
  have h6 : pBigSwapSeg.length = 7 := pBigSwapSeg_length
  simp only [pBigS]
  rw [
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_left (by omega)]
  congr 1
  omega

/-- The form of `p_big` at body index `32 + k` is the `k`-th form of its segment. -/
theorem pBigS_allocFree2 {k : Nat} (hk : k < 3) :
    pBigS[32 + k]? = pBigAllocFreeSeg[k]? := by
  have h1 : pBigBranchSeg.length = 4 := pBigBranchSeg_length
  have h2 : pBigCryptoWrapSeg.length = 9 := pBigCryptoWrapSeg_length
  have h3 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h4 : pBigAllocFailSeg.length = 2 := pBigAllocFailSeg_length
  have h5 : pBigAccessSeg.length = 7 := pBigAccessSeg_length
  have h6 : pBigSwapSeg.length = 7 := pBigSwapSeg_length
  have h7 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  simp only [pBigS]
  rw [
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_left (by omega)]
  congr 1
  omega

/-- The form of `p_big` at body index `35 + k` is the `k`-th form of its segment. -/
theorem pBigS_quarantine {k : Nat} (hk : k < 6) :
    pBigS[35 + k]? = pBigQuarantineSeg[k]? := by
  have h1 : pBigBranchSeg.length = 4 := pBigBranchSeg_length
  have h2 : pBigCryptoWrapSeg.length = 9 := pBigCryptoWrapSeg_length
  have h3 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h4 : pBigAllocFailSeg.length = 2 := pBigAllocFailSeg_length
  have h5 : pBigAccessSeg.length = 7 := pBigAccessSeg_length
  have h6 : pBigSwapSeg.length = 7 := pBigSwapSeg_length
  have h7 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h8 : pBigQuarantineSeg.length = 6 := pBigQuarantineSeg_length
  simp only [pBigS]
  rw [
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_left (by omega)]
  congr 1
  omega

/-- The form of `p_big` at body index `41 + k` is the `k`-th form of its segment. -/
theorem pBigS_erase {k : Nat} (hk : k < 7) :
    pBigS[41 + k]? = pBigEraseSeg[k]? := by
  have h1 : pBigBranchSeg.length = 4 := pBigBranchSeg_length
  have h2 : pBigCryptoWrapSeg.length = 9 := pBigCryptoWrapSeg_length
  have h3 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h4 : pBigAllocFailSeg.length = 2 := pBigAllocFailSeg_length
  have h5 : pBigAccessSeg.length = 7 := pBigAccessSeg_length
  have h6 : pBigSwapSeg.length = 7 := pBigSwapSeg_length
  have h7 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h8 : pBigQuarantineSeg.length = 6 := pBigQuarantineSeg_length
  have h9 : pBigEraseSeg.length = 7 := pBigEraseSeg_length
  simp only [pBigS]
  rw [
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_left (by omega)]
  congr 1
  omega

end Gabbro.Core.Goal.M1
