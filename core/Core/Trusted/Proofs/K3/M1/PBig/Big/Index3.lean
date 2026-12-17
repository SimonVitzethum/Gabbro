module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.Index2

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Segment index facts of `p_big` (assignment K3-W3), third part: the form at every body
  index of the remaining segments.
-/

/-- The form of `p_big` at body index `127 + k` is the `k`-th form of its segment. -/
theorem pBigS_mac {k : Nat} (hk : k < 7) :
    pBigS[127 + k]? = pBigMacSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigFenceSeg, pBigLockSeg, pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg]
    ) (pre := ((((((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg (pBigBase + 26) (pBigBase + 27))
        ++ pBigAllocFailSeg)
      ++ pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52)) ++ pBigQuarantineSeg) ++
          pBigEraseSeg) ++
        pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg) ++ pBigShareSeg) ++
          pBigCtEqSeg) ++ pBigReleasedSeg) ++ pBigHashSeg)) (seg := pBigMacSeg) (a := 127)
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
        pBigReleasedSeg_length,
        pBigHashSeg_length])
    (by rw [pBigMacSeg_length]; exact hk)

/-- The form of `p_big` at body index `134 + k` is the `k`-th form of its segment. -/
theorem pBigS_fence {k : Nat} (hk : k < 1) :
    pBigS[134 + k]? = pBigFenceSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigLockSeg, pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg]
    ) (pre := (((((((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg (pBigBase + 26) (pBigBase +
        27)) ++ pBigAllocFailSeg)
      ++ pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52)) ++ pBigQuarantineSeg) ++
          pBigEraseSeg) ++
        pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg) ++ pBigShareSeg) ++
          pBigCtEqSeg) ++ pBigReleasedSeg) ++ pBigHashSeg) ++ pBigMacSeg)) (seg := pBigFenceSeg) (a := 134)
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
        pBigReleasedSeg_length,
        pBigHashSeg_length,
        pBigMacSeg_length])
    (by rw [pBigFenceSeg_length]; exact hk)

/-- The form of `p_big` at body index `135 + k` is the `k`-th form of its segment. -/
theorem pBigS_lock {k : Nat} (hk : k < 2) :
    pBigS[135 + k]? = pBigLockSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg]
    ) (pre := ((((((((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg (pBigBase + 26) (pBigBase +
        27)) ++ pBigAllocFailSeg)
      ++ pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52)) ++ pBigQuarantineSeg) ++
          pBigEraseSeg) ++
        pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg) ++ pBigShareSeg) ++
          pBigCtEqSeg) ++ pBigReleasedSeg) ++ pBigHashSeg) ++ pBigMacSeg) ++ pBigFenceSeg)) (seg :=
            pBigLockSeg) (a := 135)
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
        pBigReleasedSeg_length,
        pBigHashSeg_length,
        pBigMacSeg_length,
        pBigFenceSeg_length])
    (by rw [pBigLockSeg_length]; exact hk)

/-- The form of `p_big` at body index `137 + k` is the `k`-th form of its segment. -/
theorem pBigS_mark {k : Nat} (hk : k < 2) :
    pBigS[137 + k]? = pBigMarkSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg]
    ) (pre := (((((((((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg (pBigBase + 26) (pBigBase +
        27)) ++
      pBigAllocFailSeg) ++ pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52)) ++
          pBigQuarantineSeg) ++
        pBigEraseSeg) ++ pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg) ++
          pBigShareSeg) ++ pBigCtEqSeg) ++ pBigReleasedSeg) ++ pBigHashSeg) ++ pBigMacSeg) ++ pBigFenceSeg)
            ++ pBigLockSeg)) (seg := pBigMarkSeg) (a := 137)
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
        pBigReleasedSeg_length,
        pBigHashSeg_length,
        pBigMacSeg_length,
        pBigFenceSeg_length,
        pBigLockSeg_length])
    (by rw [pBigMarkSeg_length]; exact hk)

/-- The form of `p_big` at body index `139 + k` is the `k`-th form of its segment. -/
theorem pBigS_assert {k : Nat} (hk : k < 2) :
    pBigS[139 + k]? = pBigAssertSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigSwitchSeg, pBigAuthSeg, pBigTailSeg]
    ) (pre := ((((((((((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg (pBigBase + 26) (pBigBase +
        27)) ++
      pBigAllocFailSeg) ++ pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52)) ++
          pBigQuarantineSeg) ++
        pBigEraseSeg) ++ pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg) ++
          pBigShareSeg) ++ pBigCtEqSeg) ++ pBigReleasedSeg) ++ pBigHashSeg) ++ pBigMacSeg) ++ pBigFenceSeg)
            ++ pBigLockSeg) ++ pBigMarkSeg)) (seg := pBigAssertSeg) (a := 139)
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
        pBigReleasedSeg_length,
        pBigHashSeg_length,
        pBigMacSeg_length,
        pBigFenceSeg_length,
        pBigLockSeg_length,
        pBigMarkSeg_length])
    (by rw [pBigAssertSeg_length]; exact hk)

/-- The form of `p_big` at body index `141 + k` is the `k`-th form of its segment. -/
theorem pBigS_switch {k : Nat} (hk : k < 2) :
    pBigS[141 + k]? = pBigSwitchSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigAuthSeg, pBigTailSeg]
    ) (pre := (((((((((((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg (pBigBase + 26) (pBigBase +
        27)) ++
      pBigAllocFailSeg) ++ pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52)) ++
          pBigQuarantineSeg) ++
        pBigEraseSeg) ++ pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg) ++
          pBigShareSeg) ++ pBigCtEqSeg) ++ pBigReleasedSeg) ++ pBigHashSeg) ++ pBigMacSeg) ++ pBigFenceSeg)
            ++ pBigLockSeg) ++ pBigMarkSeg) ++ pBigAssertSeg)) (seg := pBigSwitchSeg) (a := 141)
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
        pBigReleasedSeg_length,
        pBigHashSeg_length,
        pBigMacSeg_length,
        pBigFenceSeg_length,
        pBigLockSeg_length,
        pBigMarkSeg_length,
        pBigAssertSeg_length])
    (by rw [pBigSwitchSeg_length]; exact hk)

/-- The form of `p_big` at body index `143 + k` is the `k`-th form of its segment. -/
theorem pBigS_auth {k : Nat} (hk : k < 4) :
    pBigS[143 + k]? = pBigAuthSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigTailSeg]
    ) (pre := ((((((((((((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg (pBigBase + 26) (pBigBase
        + 27)) ++
      pBigAllocFailSeg) ++ pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52)) ++
          pBigQuarantineSeg) ++
        pBigEraseSeg) ++ pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg) ++
          pBigShareSeg) ++ pBigCtEqSeg) ++ pBigReleasedSeg) ++ pBigHashSeg) ++ pBigMacSeg) ++ pBigFenceSeg)
            ++ pBigLockSeg) ++ pBigMarkSeg) ++ pBigAssertSeg) ++ pBigSwitchSeg)) (seg := pBigAuthSeg) (a := 143)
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
        pBigReleasedSeg_length,
        pBigHashSeg_length,
        pBigMacSeg_length,
        pBigFenceSeg_length,
        pBigLockSeg_length,
        pBigMarkSeg_length,
        pBigAssertSeg_length,
        pBigSwitchSeg_length])
    (by rw [pBigAuthSeg_length]; exact hk)

/-- The form of `p_big` at body index `147 + k` is the `k`-th form of its segment. -/
theorem pBigS_tail {k : Nat} (hk : k < 1) :
    pBigS[147 + k]? = pBigTailSeg[k]? :=
  getElem?_chainFrom (R :=
    []
    ) (pre := (((((((((((((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg (pBigBase + 26) (pBigBase
        + 27)) ++
      pBigAllocFailSeg) ++ pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52)) ++
          pBigQuarantineSeg) ++
        pBigEraseSeg) ++ pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg) ++
          pBigShareSeg) ++ pBigCtEqSeg) ++ pBigReleasedSeg) ++ pBigHashSeg) ++ pBigMacSeg) ++ pBigFenceSeg)
            ++ pBigLockSeg) ++ pBigMarkSeg) ++ pBigAssertSeg) ++ pBigSwitchSeg) ++ pBigAuthSeg)) (seg :=
              pBigTailSeg) (a := 147)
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
        pBigReleasedSeg_length,
        pBigHashSeg_length,
        pBigMacSeg_length,
        pBigFenceSeg_length,
        pBigLockSeg_length,
        pBigMarkSeg_length,
        pBigAssertSeg_length,
        pBigSwitchSeg_length,
        pBigAuthSeg_length])
    (by rw [pBigTailSeg_length]; exact hk)

end Gabbro.Core.Goal.M1
