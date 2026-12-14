module

public import Core.Trusted.Proofs.K3.M1.Big.Index

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Segment index facts of `p_big` (assignment K3-W3), second part: the form at every body
  index of the next eight segments.
-/

/-- The form of `p_big` at body index `48 + k` is the `k`-th form of its segment. -/
theorem pBigS_persist {k : Nat} (hk : k < 7) :
    pBigS[48 + k]? = pBigPersistSeg[k]? := by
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
    List.getElem?_append_left (by omega)]
  congr 1
  omega

/-- The form of `p_big` at body index `55 + k` is the `k`-th form of its segment. -/
theorem pBigS_protect {k : Nat} (hk : k < 6) :
    pBigS[55 + k]? = pBigProtectSeg[k]? := by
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
    List.getElem?_append_left (by omega)]
  congr 1
  omega

/-- The form of `p_big` at body index `61 + k` is the `k`-th form of its segment. -/
theorem pBigS_revoke {k : Nat} (hk : k < 6) :
    pBigS[61 + k]? = pBigRevokeSeg[k]? := by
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
    List.getElem?_append_left (by omega)]
  congr 1
  omega

/-- The form of `p_big` at body index `67 + k` is the `k`-th form of its segment. -/
theorem pBigS_grant {k : Nat} (hk : k < 4) :
    pBigS[67 + k]? = pBigGrantSeg[k]? := by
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
    List.getElem?_append_left (by omega)]
  congr 1
  omega

/-- The form of `p_big` at body index `71 + k` is the `k`-th form of its segment. -/
theorem pBigS_share {k : Nat} (hk : k < 5) :
    pBigS[71 + k]? = pBigShareSeg[k]? := by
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
    List.getElem?_append_left (by omega)]
  congr 1
  omega

/-- The form of `p_big` at body index `76 + k` is the `k`-th form of its segment. -/
theorem pBigS_ctEq {k : Nat} (hk : k < 10) :
    pBigS[76 + k]? = pBigCtEqSeg[k]? := by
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
    List.getElem?_append_left (by omega)]
  congr 1
  omega

/-- The form of `p_big` at body index `86 + k` is the `k`-th form of its segment. -/
theorem pBigS_released {k : Nat} (hk : k < 1) :
    pBigS[86 + k]? = pBigReleasedSeg[k]? := by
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
    List.getElem?_append_left (by omega)]
  congr 1
  omega

/-- The form of `p_big` at body index `87 + k` is the `k`-th form of its segment. -/
theorem pBigS_hash {k : Nat} (hk : k < 3) :
    pBigS[87 + k]? = pBigHashSeg[k]? := by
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
    List.getElem?_append_left (by omega)]
  congr 1
  omega

end Gabbro.Core.Goal.M1
