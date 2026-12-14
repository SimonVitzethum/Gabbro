module

public import Core.Trusted.Proofs.K3.M1.Big.Index2

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Segment index facts of `p_big` (assignment K3-W3), third part: the form at every body
  index of the remaining segments.
-/

/-- The form of `p_big` at body index `90 + k` is the `k`-th form of its segment. -/
theorem pBigS_mac {k : Nat} (hk : k < 5) :
    pBigS[90 + k]? = pBigMacSeg[k]? := by
  have h1 : pBigBranchSeg.length = 4 := pBigBranchSeg_length
  have h2 : pBigCryptoWrapSeg.length = 9 := pBigCryptoWrapSeg_length
  have h3 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h4 : pBigAllocFailSeg.length = 2 := pBigAllocFailSeg_length
  have h5 : pBigAccessSeg.length = 7 := pBigAccessSeg_length
  have h6 : pBigSwapSeg.length = 7 := pBigSwapSeg_length
  have h7 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h8 : pBigQuarantineSeg.length = 6 := pBigQuarantineSeg_length
  have h9 : pBigEraseSeg.length = 7 := pBigEraseSeg_length
  have h10 : pBigPersistSeg.length = 7 := pBigPersistSeg_length
  have h11 : pBigProtectSeg.length = 6 := pBigProtectSeg_length
  have h12 : pBigRevokeSeg.length = 6 := pBigRevokeSeg_length
  have h13 : pBigGrantSeg.length = 4 := pBigGrantSeg_length
  have h14 : pBigShareSeg.length = 5 := pBigShareSeg_length
  have h15 : pBigCtEqSeg.length = 10 := pBigCtEqSeg_length
  have h16 : pBigReleasedSeg.length = 1 := pBigReleasedSeg_length
  have h17 : pBigHashSeg.length = 3 := pBigHashSeg_length
  have h18 : pBigMacSeg.length = 5 := pBigMacSeg_length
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
    List.getElem?_append_right (by omega),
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

/-- The form of `p_big` at body index `95 + k` is the `k`-th form of its segment. -/
theorem pBigS_fence {k : Nat} (hk : k < 1) :
    pBigS[95 + k]? = pBigFenceSeg[k]? := by
  have h1 : pBigBranchSeg.length = 4 := pBigBranchSeg_length
  have h2 : pBigCryptoWrapSeg.length = 9 := pBigCryptoWrapSeg_length
  have h3 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h4 : pBigAllocFailSeg.length = 2 := pBigAllocFailSeg_length
  have h5 : pBigAccessSeg.length = 7 := pBigAccessSeg_length
  have h6 : pBigSwapSeg.length = 7 := pBigSwapSeg_length
  have h7 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h8 : pBigQuarantineSeg.length = 6 := pBigQuarantineSeg_length
  have h9 : pBigEraseSeg.length = 7 := pBigEraseSeg_length
  have h10 : pBigPersistSeg.length = 7 := pBigPersistSeg_length
  have h11 : pBigProtectSeg.length = 6 := pBigProtectSeg_length
  have h12 : pBigRevokeSeg.length = 6 := pBigRevokeSeg_length
  have h13 : pBigGrantSeg.length = 4 := pBigGrantSeg_length
  have h14 : pBigShareSeg.length = 5 := pBigShareSeg_length
  have h15 : pBigCtEqSeg.length = 10 := pBigCtEqSeg_length
  have h16 : pBigReleasedSeg.length = 1 := pBigReleasedSeg_length
  have h17 : pBigHashSeg.length = 3 := pBigHashSeg_length
  have h18 : pBigMacSeg.length = 5 := pBigMacSeg_length
  have h19 : pBigFenceSeg.length = 1 := pBigFenceSeg_length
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
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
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

/-- The form of `p_big` at body index `96 + k` is the `k`-th form of its segment. -/
theorem pBigS_lock {k : Nat} (hk : k < 3) :
    pBigS[96 + k]? = pBigLockSeg[k]? := by
  have h1 : pBigBranchSeg.length = 4 := pBigBranchSeg_length
  have h2 : pBigCryptoWrapSeg.length = 9 := pBigCryptoWrapSeg_length
  have h3 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h4 : pBigAllocFailSeg.length = 2 := pBigAllocFailSeg_length
  have h5 : pBigAccessSeg.length = 7 := pBigAccessSeg_length
  have h6 : pBigSwapSeg.length = 7 := pBigSwapSeg_length
  have h7 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h8 : pBigQuarantineSeg.length = 6 := pBigQuarantineSeg_length
  have h9 : pBigEraseSeg.length = 7 := pBigEraseSeg_length
  have h10 : pBigPersistSeg.length = 7 := pBigPersistSeg_length
  have h11 : pBigProtectSeg.length = 6 := pBigProtectSeg_length
  have h12 : pBigRevokeSeg.length = 6 := pBigRevokeSeg_length
  have h13 : pBigGrantSeg.length = 4 := pBigGrantSeg_length
  have h14 : pBigShareSeg.length = 5 := pBigShareSeg_length
  have h15 : pBigCtEqSeg.length = 10 := pBigCtEqSeg_length
  have h16 : pBigReleasedSeg.length = 1 := pBigReleasedSeg_length
  have h17 : pBigHashSeg.length = 3 := pBigHashSeg_length
  have h18 : pBigMacSeg.length = 5 := pBigMacSeg_length
  have h19 : pBigFenceSeg.length = 1 := pBigFenceSeg_length
  have h20 : pBigLockSeg.length = 3 := pBigLockSeg_length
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
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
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

/-- The form of `p_big` at body index `99 + k` is the `k`-th form of its segment. -/
theorem pBigS_mark {k : Nat} (hk : k < 2) :
    pBigS[99 + k]? = pBigMarkSeg[k]? := by
  have h1 : pBigBranchSeg.length = 4 := pBigBranchSeg_length
  have h2 : pBigCryptoWrapSeg.length = 9 := pBigCryptoWrapSeg_length
  have h3 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h4 : pBigAllocFailSeg.length = 2 := pBigAllocFailSeg_length
  have h5 : pBigAccessSeg.length = 7 := pBigAccessSeg_length
  have h6 : pBigSwapSeg.length = 7 := pBigSwapSeg_length
  have h7 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h8 : pBigQuarantineSeg.length = 6 := pBigQuarantineSeg_length
  have h9 : pBigEraseSeg.length = 7 := pBigEraseSeg_length
  have h10 : pBigPersistSeg.length = 7 := pBigPersistSeg_length
  have h11 : pBigProtectSeg.length = 6 := pBigProtectSeg_length
  have h12 : pBigRevokeSeg.length = 6 := pBigRevokeSeg_length
  have h13 : pBigGrantSeg.length = 4 := pBigGrantSeg_length
  have h14 : pBigShareSeg.length = 5 := pBigShareSeg_length
  have h15 : pBigCtEqSeg.length = 10 := pBigCtEqSeg_length
  have h16 : pBigReleasedSeg.length = 1 := pBigReleasedSeg_length
  have h17 : pBigHashSeg.length = 3 := pBigHashSeg_length
  have h18 : pBigMacSeg.length = 5 := pBigMacSeg_length
  have h19 : pBigFenceSeg.length = 1 := pBigFenceSeg_length
  have h20 : pBigLockSeg.length = 3 := pBigLockSeg_length
  have h21 : pBigMarkSeg.length = 2 := pBigMarkSeg_length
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
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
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

/-- The form of `p_big` at body index `101 + k` is the `k`-th form of its segment. -/
theorem pBigS_assert {k : Nat} (hk : k < 2) :
    pBigS[101 + k]? = pBigAssertSeg[k]? := by
  have h1 : pBigBranchSeg.length = 4 := pBigBranchSeg_length
  have h2 : pBigCryptoWrapSeg.length = 9 := pBigCryptoWrapSeg_length
  have h3 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h4 : pBigAllocFailSeg.length = 2 := pBigAllocFailSeg_length
  have h5 : pBigAccessSeg.length = 7 := pBigAccessSeg_length
  have h6 : pBigSwapSeg.length = 7 := pBigSwapSeg_length
  have h7 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h8 : pBigQuarantineSeg.length = 6 := pBigQuarantineSeg_length
  have h9 : pBigEraseSeg.length = 7 := pBigEraseSeg_length
  have h10 : pBigPersistSeg.length = 7 := pBigPersistSeg_length
  have h11 : pBigProtectSeg.length = 6 := pBigProtectSeg_length
  have h12 : pBigRevokeSeg.length = 6 := pBigRevokeSeg_length
  have h13 : pBigGrantSeg.length = 4 := pBigGrantSeg_length
  have h14 : pBigShareSeg.length = 5 := pBigShareSeg_length
  have h15 : pBigCtEqSeg.length = 10 := pBigCtEqSeg_length
  have h16 : pBigReleasedSeg.length = 1 := pBigReleasedSeg_length
  have h17 : pBigHashSeg.length = 3 := pBigHashSeg_length
  have h18 : pBigMacSeg.length = 5 := pBigMacSeg_length
  have h19 : pBigFenceSeg.length = 1 := pBigFenceSeg_length
  have h20 : pBigLockSeg.length = 3 := pBigLockSeg_length
  have h21 : pBigMarkSeg.length = 2 := pBigMarkSeg_length
  have h22 : pBigAssertSeg.length = 2 := pBigAssertSeg_length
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
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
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

/-- The form of `p_big` at body index `103 + k` is the `k`-th form of its segment. -/
theorem pBigS_switch {k : Nat} (hk : k < 2) :
    pBigS[103 + k]? = pBigSwitchSeg[k]? := by
  have h1 : pBigBranchSeg.length = 4 := pBigBranchSeg_length
  have h2 : pBigCryptoWrapSeg.length = 9 := pBigCryptoWrapSeg_length
  have h3 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h4 : pBigAllocFailSeg.length = 2 := pBigAllocFailSeg_length
  have h5 : pBigAccessSeg.length = 7 := pBigAccessSeg_length
  have h6 : pBigSwapSeg.length = 7 := pBigSwapSeg_length
  have h7 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h8 : pBigQuarantineSeg.length = 6 := pBigQuarantineSeg_length
  have h9 : pBigEraseSeg.length = 7 := pBigEraseSeg_length
  have h10 : pBigPersistSeg.length = 7 := pBigPersistSeg_length
  have h11 : pBigProtectSeg.length = 6 := pBigProtectSeg_length
  have h12 : pBigRevokeSeg.length = 6 := pBigRevokeSeg_length
  have h13 : pBigGrantSeg.length = 4 := pBigGrantSeg_length
  have h14 : pBigShareSeg.length = 5 := pBigShareSeg_length
  have h15 : pBigCtEqSeg.length = 10 := pBigCtEqSeg_length
  have h16 : pBigReleasedSeg.length = 1 := pBigReleasedSeg_length
  have h17 : pBigHashSeg.length = 3 := pBigHashSeg_length
  have h18 : pBigMacSeg.length = 5 := pBigMacSeg_length
  have h19 : pBigFenceSeg.length = 1 := pBigFenceSeg_length
  have h20 : pBigLockSeg.length = 3 := pBigLockSeg_length
  have h21 : pBigMarkSeg.length = 2 := pBigMarkSeg_length
  have h22 : pBigAssertSeg.length = 2 := pBigAssertSeg_length
  have h23 : pBigSwitchSeg.length = 2 := pBigSwitchSeg_length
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
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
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

/-- The form of `p_big` at body index `105 + k` is the `k`-th form of its segment. -/
theorem pBigS_auth {k : Nat} (hk : k < 4) :
    pBigS[105 + k]? = pBigAuthSeg[k]? := by
  have h1 : pBigBranchSeg.length = 4 := pBigBranchSeg_length
  have h2 : pBigCryptoWrapSeg.length = 9 := pBigCryptoWrapSeg_length
  have h3 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h4 : pBigAllocFailSeg.length = 2 := pBigAllocFailSeg_length
  have h5 : pBigAccessSeg.length = 7 := pBigAccessSeg_length
  have h6 : pBigSwapSeg.length = 7 := pBigSwapSeg_length
  have h7 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h8 : pBigQuarantineSeg.length = 6 := pBigQuarantineSeg_length
  have h9 : pBigEraseSeg.length = 7 := pBigEraseSeg_length
  have h10 : pBigPersistSeg.length = 7 := pBigPersistSeg_length
  have h11 : pBigProtectSeg.length = 6 := pBigProtectSeg_length
  have h12 : pBigRevokeSeg.length = 6 := pBigRevokeSeg_length
  have h13 : pBigGrantSeg.length = 4 := pBigGrantSeg_length
  have h14 : pBigShareSeg.length = 5 := pBigShareSeg_length
  have h15 : pBigCtEqSeg.length = 10 := pBigCtEqSeg_length
  have h16 : pBigReleasedSeg.length = 1 := pBigReleasedSeg_length
  have h17 : pBigHashSeg.length = 3 := pBigHashSeg_length
  have h18 : pBigMacSeg.length = 5 := pBigMacSeg_length
  have h19 : pBigFenceSeg.length = 1 := pBigFenceSeg_length
  have h20 : pBigLockSeg.length = 3 := pBigLockSeg_length
  have h21 : pBigMarkSeg.length = 2 := pBigMarkSeg_length
  have h22 : pBigAssertSeg.length = 2 := pBigAssertSeg_length
  have h23 : pBigSwitchSeg.length = 2 := pBigSwitchSeg_length
  have h24 : pBigAuthSeg.length = 4 := pBigAuthSeg_length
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
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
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

/-- The form of `p_big` at body index `109 + k` is the `k`-th form of its segment. -/
theorem pBigS_tail {k : Nat} (hk : k < 1) :
    pBigS[109 + k]? = pBigTailSeg[k]? := by
  have h1 : pBigBranchSeg.length = 4 := pBigBranchSeg_length
  have h2 : pBigCryptoWrapSeg.length = 9 := pBigCryptoWrapSeg_length
  have h3 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h4 : pBigAllocFailSeg.length = 2 := pBigAllocFailSeg_length
  have h5 : pBigAccessSeg.length = 7 := pBigAccessSeg_length
  have h6 : pBigSwapSeg.length = 7 := pBigSwapSeg_length
  have h7 : pBigAllocFreeSeg.length = 3 := pBigAllocFreeSeg_length
  have h8 : pBigQuarantineSeg.length = 6 := pBigQuarantineSeg_length
  have h9 : pBigEraseSeg.length = 7 := pBigEraseSeg_length
  have h10 : pBigPersistSeg.length = 7 := pBigPersistSeg_length
  have h11 : pBigProtectSeg.length = 6 := pBigProtectSeg_length
  have h12 : pBigRevokeSeg.length = 6 := pBigRevokeSeg_length
  have h13 : pBigGrantSeg.length = 4 := pBigGrantSeg_length
  have h14 : pBigShareSeg.length = 5 := pBigShareSeg_length
  have h15 : pBigCtEqSeg.length = 10 := pBigCtEqSeg_length
  have h16 : pBigReleasedSeg.length = 1 := pBigReleasedSeg_length
  have h17 : pBigHashSeg.length = 3 := pBigHashSeg_length
  have h18 : pBigMacSeg.length = 5 := pBigMacSeg_length
  have h19 : pBigFenceSeg.length = 1 := pBigFenceSeg_length
  have h20 : pBigLockSeg.length = 3 := pBigLockSeg_length
  have h21 : pBigMarkSeg.length = 2 := pBigMarkSeg_length
  have h22 : pBigAssertSeg.length = 2 := pBigAssertSeg_length
  have h23 : pBigSwitchSeg.length = 2 := pBigSwitchSeg_length
  have h24 : pBigAuthSeg.length = 4 := pBigAuthSeg_length
  have h25 : pBigTailSeg.length = 1 := pBigTailSeg_length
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
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega),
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
