module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.Index

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Segment index facts of `p_big` (assignment K3-W3), second part: the form at every body
  index of the next eight segments.
-/

/-- The form of `p_big` at body index `69 + k` is the `k`-th form of its segment. -/
theorem pBigS_persist {k : Nat} (hk : k < 9) :
    pBigS[69 + k]? = pBigPersistSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigProtectSeg,
      pBigRevokeSeg,
      pBigGrantSeg,
      pBigShareSeg,
      pBigCtEqSeg,
      pBigReleasedSeg,
      pBigHashSeg,
      pBigMacSeg,
      pBigFenceSeg,
      pBigLockSeg,
      pBigMarkSeg,
      pBigAssertSeg,
      pBigSwitchSeg,
      pBigAuthSeg,
      pBigTailSeg]
    ) (pre := ((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg (pBigBase + 26) (pBigBase + 27)) ++
        pBigAllocFailSeg) ++
      pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52)) ++ pBigQuarantineSeg) ++
          pBigEraseSeg)) (seg :=
        pBigPersistSeg) (a := 69)
    (by
      simp only [List.length_append,
        pBigBranchSeg_length,
        pBigCryptoWrapSeg_length,
        pBigAllocFreeSeg_length,
        pBigAllocFailSeg_length,
        pBigAccessSeg_length,
        pBigSwapSeg_length,
        pBigAllocFreeSeg_length,
        pBigQuarantineSeg_length,
        pBigEraseSeg_length])
    (by rw [pBigPersistSeg_length]; exact hk)

/-- The form of `p_big` at body index `78 + k` is the `k`-th form of its segment. -/
theorem pBigS_protect {k : Nat} (hk : k < 8) :
    pBigS[78 + k]? = pBigProtectSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigRevokeSeg,
      pBigGrantSeg,
      pBigShareSeg,
      pBigCtEqSeg,
      pBigReleasedSeg,
      pBigHashSeg,
      pBigMacSeg,
      pBigFenceSeg,
      pBigLockSeg,
      pBigMarkSeg,
      pBigAssertSeg,
      pBigSwitchSeg,
      pBigAuthSeg,
      pBigTailSeg]
    ) (pre := (((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg (pBigBase + 26) (pBigBase + 27)) ++
        pBigAllocFailSeg) ++
      pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52)) ++ pBigQuarantineSeg) ++
          pBigEraseSeg) ++
        pBigPersistSeg)) (seg := pBigProtectSeg) (a := 78)
    (by
      simp only [List.length_append,
        pBigBranchSeg_length,
        pBigCryptoWrapSeg_length,
        pBigAllocFreeSeg_length,
        pBigAllocFailSeg_length,
        pBigAccessSeg_length,
        pBigSwapSeg_length,
        pBigAllocFreeSeg_length,
        pBigQuarantineSeg_length,
        pBigEraseSeg_length,
        pBigPersistSeg_length])
    (by rw [pBigProtectSeg_length]; exact hk)

/-- The form of `p_big` at body index `86 + k` is the `k`-th form of its segment. -/
theorem pBigS_revoke {k : Nat} (hk : k < 8) :
    pBigS[86 + k]? = pBigRevokeSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigGrantSeg,
      pBigShareSeg,
      pBigCtEqSeg,
      pBigReleasedSeg,
      pBigHashSeg,
      pBigMacSeg,
      pBigFenceSeg,
      pBigLockSeg,
      pBigMarkSeg,
      pBigAssertSeg,
      pBigSwitchSeg,
      pBigAuthSeg,
      pBigTailSeg]
    ) (pre := ((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg (pBigBase + 26) (pBigBase + 27)) ++
        pBigAllocFailSeg) ++
      pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52)) ++ pBigQuarantineSeg) ++
          pBigEraseSeg) ++
        pBigPersistSeg) ++ pBigProtectSeg)) (seg := pBigRevokeSeg) (a := 86)
    (by
      simp only [List.length_append,
        pBigBranchSeg_length,
        pBigCryptoWrapSeg_length,
        pBigAllocFreeSeg_length,
        pBigAllocFailSeg_length,
        pBigAccessSeg_length,
        pBigSwapSeg_length,
        pBigAllocFreeSeg_length,
        pBigQuarantineSeg_length,
        pBigEraseSeg_length,
        pBigPersistSeg_length,
        pBigProtectSeg_length])
    (by rw [pBigRevokeSeg_length]; exact hk)

/-- The form of `p_big` at body index `94 + k` is the `k`-th form of its segment. -/
theorem pBigS_grant {k : Nat} (hk : k < 6) :
    pBigS[94 + k]? = pBigGrantSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigShareSeg,
      pBigCtEqSeg,
      pBigReleasedSeg,
      pBigHashSeg,
      pBigMacSeg,
      pBigFenceSeg,
      pBigLockSeg,
      pBigMarkSeg,
      pBigAssertSeg,
      pBigSwitchSeg,
      pBigAuthSeg,
      pBigTailSeg]
    ) (pre := (((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg (pBigBase + 26) (pBigBase + 27)) ++
        pBigAllocFailSeg) ++
      pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52)) ++ pBigQuarantineSeg) ++
          pBigEraseSeg) ++
        pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg)) (seg := pBigGrantSeg) (a := 94)
    (by
      simp only [List.length_append,
        pBigBranchSeg_length,
        pBigCryptoWrapSeg_length,
        pBigAllocFreeSeg_length,
        pBigAllocFailSeg_length,
        pBigAccessSeg_length,
        pBigSwapSeg_length,
        pBigAllocFreeSeg_length,
        pBigQuarantineSeg_length,
        pBigEraseSeg_length,
        pBigPersistSeg_length,
        pBigProtectSeg_length,
        pBigRevokeSeg_length])
    (by rw [pBigGrantSeg_length]; exact hk)

/-- The form of `p_big` at body index `100 + k` is the `k`-th form of its segment. -/
theorem pBigS_share {k : Nat} (hk : k < 7) :
    pBigS[100 + k]? = pBigShareSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigCtEqSeg,
      pBigReleasedSeg,
      pBigHashSeg,
      pBigMacSeg,
      pBigFenceSeg,
      pBigLockSeg,
      pBigMarkSeg,
      pBigAssertSeg,
      pBigSwitchSeg,
      pBigAuthSeg,
      pBigTailSeg]
    ) (pre := ((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg (pBigBase + 26) (pBigBase + 27)) ++
        pBigAllocFailSeg) ++
      pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52)) ++ pBigQuarantineSeg) ++
          pBigEraseSeg) ++
        pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg)) (seg := pBigShareSeg) (a := 100)
    (by
      simp only [List.length_append,
        pBigBranchSeg_length,
        pBigCryptoWrapSeg_length,
        pBigAllocFreeSeg_length,
        pBigAllocFailSeg_length,
        pBigAccessSeg_length,
        pBigSwapSeg_length,
        pBigAllocFreeSeg_length,
        pBigQuarantineSeg_length,
        pBigEraseSeg_length,
        pBigPersistSeg_length,
        pBigProtectSeg_length,
        pBigRevokeSeg_length,
        pBigGrantSeg_length])
    (by rw [pBigShareSeg_length]; exact hk)

/-- The form of `p_big` at body index `107 + k` is the `k`-th form of its segment. -/
theorem pBigS_ctEq {k : Nat} (hk : k < 16) :
    pBigS[107 + k]? = pBigCtEqSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigReleasedSeg,
      pBigHashSeg,
      pBigMacSeg,
      pBigFenceSeg,
      pBigLockSeg,
      pBigMarkSeg,
      pBigAssertSeg,
      pBigSwitchSeg,
      pBigAuthSeg,
      pBigTailSeg]
    ) (pre := (((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg (pBigBase + 26) (pBigBase + 27)) ++
        pBigAllocFailSeg) ++
      pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52)) ++ pBigQuarantineSeg) ++
          pBigEraseSeg) ++
        pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg) ++ pBigShareSeg)) (seg :=
          pBigCtEqSeg) (a := 107)
    (by
      simp only [List.length_append,
        pBigBranchSeg_length,
        pBigCryptoWrapSeg_length,
        pBigAllocFreeSeg_length,
        pBigAllocFailSeg_length,
        pBigAccessSeg_length,
        pBigSwapSeg_length,
        pBigAllocFreeSeg_length,
        pBigQuarantineSeg_length,
        pBigEraseSeg_length,
        pBigPersistSeg_length,
        pBigProtectSeg_length,
        pBigRevokeSeg_length,
        pBigGrantSeg_length,
        pBigShareSeg_length])
    (by rw [pBigCtEqSeg_length]; exact hk)

/-- The form of `p_big` at body index `123 + k` is the `k`-th form of its segment. -/
theorem pBigS_released {k : Nat} (hk : k < 1) :
    pBigS[123 + k]? = pBigReleasedSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigHashSeg,
      pBigMacSeg,
      pBigFenceSeg,
      pBigLockSeg,
      pBigMarkSeg,
      pBigAssertSeg,
      pBigSwitchSeg,
      pBigAuthSeg,
      pBigTailSeg]
    ) (pre := ((((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg (pBigBase + 26) (pBigBase + 27))
        ++ pBigAllocFailSeg) ++
      pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52)) ++ pBigQuarantineSeg) ++
          pBigEraseSeg) ++
        pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg) ++ pBigShareSeg) ++
          pBigCtEqSeg)) (seg := pBigReleasedSeg) (a := 123)
    (by
      simp only [List.length_append,
        pBigBranchSeg_length,
        pBigCryptoWrapSeg_length,
        pBigAllocFreeSeg_length,
        pBigAllocFailSeg_length,
        pBigAccessSeg_length,
        pBigSwapSeg_length,
        pBigAllocFreeSeg_length,
        pBigQuarantineSeg_length,
        pBigEraseSeg_length,
        pBigPersistSeg_length,
        pBigProtectSeg_length,
        pBigRevokeSeg_length,
        pBigGrantSeg_length,
        pBigShareSeg_length,
        pBigCtEqSeg_length])
    (by rw [pBigReleasedSeg_length]; exact hk)

/-- The form of `p_big` at body index `124 + k` is the `k`-th form of its segment. -/
theorem pBigS_hash {k : Nat} (hk : k < 3) :
    pBigS[124 + k]? = pBigHashSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigMacSeg,
      pBigFenceSeg,
      pBigLockSeg,
      pBigMarkSeg,
      pBigAssertSeg,
      pBigSwitchSeg,
      pBigAuthSeg,
      pBigTailSeg]
    ) (pre := (((((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg (pBigBase + 26) (pBigBase + 27))
        ++ pBigAllocFailSeg) ++
      pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52)) ++ pBigQuarantineSeg) ++
          pBigEraseSeg) ++
        pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg) ++ pBigShareSeg) ++
          pBigCtEqSeg) ++ pBigReleasedSeg)) (seg := pBigHashSeg) (a := 124)
    (by
      simp only [List.length_append,
        pBigBranchSeg_length,
        pBigCryptoWrapSeg_length,
        pBigAllocFreeSeg_length,
        pBigAllocFailSeg_length,
        pBigAccessSeg_length,
        pBigSwapSeg_length,
        pBigAllocFreeSeg_length,
        pBigQuarantineSeg_length,
        pBigEraseSeg_length,
        pBigPersistSeg_length,
        pBigProtectSeg_length,
        pBigRevokeSeg_length,
        pBigGrantSeg_length,
        pBigShareSeg_length,
        pBigCtEqSeg_length,
        pBigReleasedSeg_length])
    (by rw [pBigHashSeg_length]; exact hk)

end Gabbro.Core.Goal.M1
