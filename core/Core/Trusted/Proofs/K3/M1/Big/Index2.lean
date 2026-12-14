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
    pBigS[48 + k]? = pBigPersistSeg[k]? :=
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
    ) (pre := ((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg) ++ pBigAllocFailSeg) ++
      pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg) ++ pBigQuarantineSeg) ++ pBigEraseSeg)) (seg :=
        pBigPersistSeg) (a := 48)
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
        pBigEraseSeg_length]
      omega)
    (by rw [pBigPersistSeg_length]; exact hk)

/-- The form of `p_big` at body index `55 + k` is the `k`-th form of its segment. -/
theorem pBigS_protect {k : Nat} (hk : k < 6) :
    pBigS[55 + k]? = pBigProtectSeg[k]? :=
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
    ) (pre := (((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg) ++ pBigAllocFailSeg) ++
      pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg) ++ pBigQuarantineSeg) ++ pBigEraseSeg) ++
        pBigPersistSeg)) (seg := pBigProtectSeg) (a := 55)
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
        pBigPersistSeg_length]
      omega)
    (by rw [pBigProtectSeg_length]; exact hk)

/-- The form of `p_big` at body index `61 + k` is the `k`-th form of its segment. -/
theorem pBigS_revoke {k : Nat} (hk : k < 6) :
    pBigS[61 + k]? = pBigRevokeSeg[k]? :=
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
    ) (pre := ((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg) ++ pBigAllocFailSeg) ++
      pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg) ++ pBigQuarantineSeg) ++ pBigEraseSeg) ++
        pBigPersistSeg) ++ pBigProtectSeg)) (seg := pBigRevokeSeg) (a := 61)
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
        pBigProtectSeg_length]
      omega)
    (by rw [pBigRevokeSeg_length]; exact hk)

/-- The form of `p_big` at body index `67 + k` is the `k`-th form of its segment. -/
theorem pBigS_grant {k : Nat} (hk : k < 4) :
    pBigS[67 + k]? = pBigGrantSeg[k]? :=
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
    ) (pre := (((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg) ++ pBigAllocFailSeg) ++
      pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg) ++ pBigQuarantineSeg) ++ pBigEraseSeg) ++
        pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg)) (seg := pBigGrantSeg) (a := 67)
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
        pBigRevokeSeg_length]
      omega)
    (by rw [pBigGrantSeg_length]; exact hk)

/-- The form of `p_big` at body index `71 + k` is the `k`-th form of its segment. -/
theorem pBigS_share {k : Nat} (hk : k < 5) :
    pBigS[71 + k]? = pBigShareSeg[k]? :=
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
    ) (pre := ((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg) ++ pBigAllocFailSeg) ++
      pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg) ++ pBigQuarantineSeg) ++ pBigEraseSeg) ++
        pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg)) (seg := pBigShareSeg) (a := 71)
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
        pBigGrantSeg_length]
      omega)
    (by rw [pBigShareSeg_length]; exact hk)

/-- The form of `p_big` at body index `76 + k` is the `k`-th form of its segment. -/
theorem pBigS_ctEq {k : Nat} (hk : k < 10) :
    pBigS[76 + k]? = pBigCtEqSeg[k]? :=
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
    ) (pre := (((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg) ++ pBigAllocFailSeg) ++
      pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg) ++ pBigQuarantineSeg) ++ pBigEraseSeg) ++
        pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg) ++ pBigShareSeg)) (seg :=
          pBigCtEqSeg) (a := 76)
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
        pBigShareSeg_length]
      omega)
    (by rw [pBigCtEqSeg_length]; exact hk)

/-- The form of `p_big` at body index `86 + k` is the `k`-th form of its segment. -/
theorem pBigS_released {k : Nat} (hk : k < 1) :
    pBigS[86 + k]? = pBigReleasedSeg[k]? :=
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
    ) (pre := ((((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg) ++ pBigAllocFailSeg) ++
      pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg) ++ pBigQuarantineSeg) ++ pBigEraseSeg) ++
        pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg) ++ pBigShareSeg) ++
          pBigCtEqSeg)) (seg := pBigReleasedSeg) (a := 86)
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
        pBigCtEqSeg_length]
      omega)
    (by rw [pBigReleasedSeg_length]; exact hk)

/-- The form of `p_big` at body index `87 + k` is the `k`-th form of its segment. -/
theorem pBigS_hash {k : Nat} (hk : k < 3) :
    pBigS[87 + k]? = pBigHashSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigMacSeg,
      pBigFenceSeg,
      pBigLockSeg,
      pBigMarkSeg,
      pBigAssertSeg,
      pBigSwitchSeg,
      pBigAuthSeg,
      pBigTailSeg]
    ) (pre := (((((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg) ++ pBigAllocFailSeg) ++
      pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg) ++ pBigQuarantineSeg) ++ pBigEraseSeg) ++
        pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg) ++ pBigShareSeg) ++
          pBigCtEqSeg) ++ pBigReleasedSeg)) (seg := pBigHashSeg) (a := 87)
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
        pBigReleasedSeg_length]
      omega)
    (by rw [pBigHashSeg_length]; exact hk)

end Gabbro.Core.Goal.M1
