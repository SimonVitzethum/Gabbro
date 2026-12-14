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
    pBigS[90 + k]? = pBigMacSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigFenceSeg, pBigLockSeg, pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg]
    ) (pre := ((((((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg) ++ pBigAllocFailSeg)
      ++ pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg) ++ pBigQuarantineSeg) ++ pBigEraseSeg) ++
        pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg) ++ pBigShareSeg) ++
          pBigCtEqSeg) ++ pBigReleasedSeg) ++ pBigHashSeg)) (seg := pBigMacSeg) (a := 90)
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
        pBigHashSeg_length]
      omega)
    (by rw [pBigMacSeg_length]; exact hk)

/-- The form of `p_big` at body index `95 + k` is the `k`-th form of its segment. -/
theorem pBigS_fence {k : Nat} (hk : k < 1) :
    pBigS[95 + k]? = pBigFenceSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigLockSeg, pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg]
    ) (pre := (((((((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg) ++ pBigAllocFailSeg)
      ++ pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg) ++ pBigQuarantineSeg) ++ pBigEraseSeg) ++
        pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg) ++ pBigShareSeg) ++
          pBigCtEqSeg) ++ pBigReleasedSeg) ++ pBigHashSeg) ++ pBigMacSeg)) (seg := pBigFenceSeg) (a := 95)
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
        pBigMacSeg_length]
      omega)
    (by rw [pBigFenceSeg_length]; exact hk)

/-- The form of `p_big` at body index `96 + k` is the `k`-th form of its segment. -/
theorem pBigS_lock {k : Nat} (hk : k < 3) :
    pBigS[96 + k]? = pBigLockSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg]
    ) (pre := ((((((((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg) ++ pBigAllocFailSeg)
      ++ pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg) ++ pBigQuarantineSeg) ++ pBigEraseSeg) ++
        pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg) ++ pBigShareSeg) ++
          pBigCtEqSeg) ++ pBigReleasedSeg) ++ pBigHashSeg) ++ pBigMacSeg) ++ pBigFenceSeg)) (seg :=
            pBigLockSeg) (a := 96)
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
        pBigFenceSeg_length]
      omega)
    (by rw [pBigLockSeg_length]; exact hk)

/-- The form of `p_big` at body index `99 + k` is the `k`-th form of its segment. -/
theorem pBigS_mark {k : Nat} (hk : k < 2) :
    pBigS[99 + k]? = pBigMarkSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg]
    ) (pre := (((((((((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg) ++
      pBigAllocFailSeg) ++ pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg) ++ pBigQuarantineSeg) ++
        pBigEraseSeg) ++ pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg) ++
          pBigShareSeg) ++ pBigCtEqSeg) ++ pBigReleasedSeg) ++ pBigHashSeg) ++ pBigMacSeg) ++ pBigFenceSeg)
            ++ pBigLockSeg)) (seg := pBigMarkSeg) (a := 99)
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
        pBigLockSeg_length]
      omega)
    (by rw [pBigMarkSeg_length]; exact hk)

/-- The form of `p_big` at body index `101 + k` is the `k`-th form of its segment. -/
theorem pBigS_assert {k : Nat} (hk : k < 2) :
    pBigS[101 + k]? = pBigAssertSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigSwitchSeg, pBigAuthSeg, pBigTailSeg]
    ) (pre := ((((((((((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg) ++
      pBigAllocFailSeg) ++ pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg) ++ pBigQuarantineSeg) ++
        pBigEraseSeg) ++ pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg) ++
          pBigShareSeg) ++ pBigCtEqSeg) ++ pBigReleasedSeg) ++ pBigHashSeg) ++ pBigMacSeg) ++ pBigFenceSeg)
            ++ pBigLockSeg) ++ pBigMarkSeg)) (seg := pBigAssertSeg) (a := 101)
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
        pBigMarkSeg_length]
      omega)
    (by rw [pBigAssertSeg_length]; exact hk)

/-- The form of `p_big` at body index `103 + k` is the `k`-th form of its segment. -/
theorem pBigS_switch {k : Nat} (hk : k < 2) :
    pBigS[103 + k]? = pBigSwitchSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigAuthSeg, pBigTailSeg]
    ) (pre := (((((((((((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg) ++
      pBigAllocFailSeg) ++ pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg) ++ pBigQuarantineSeg) ++
        pBigEraseSeg) ++ pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg) ++
          pBigShareSeg) ++ pBigCtEqSeg) ++ pBigReleasedSeg) ++ pBigHashSeg) ++ pBigMacSeg) ++ pBigFenceSeg)
            ++ pBigLockSeg) ++ pBigMarkSeg) ++ pBigAssertSeg)) (seg := pBigSwitchSeg) (a := 103)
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
        pBigAssertSeg_length]
      omega)
    (by rw [pBigSwitchSeg_length]; exact hk)

/-- The form of `p_big` at body index `105 + k` is the `k`-th form of its segment. -/
theorem pBigS_auth {k : Nat} (hk : k < 4) :
    pBigS[105 + k]? = pBigAuthSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigTailSeg]
    ) (pre := ((((((((((((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg) ++
      pBigAllocFailSeg) ++ pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg) ++ pBigQuarantineSeg) ++
        pBigEraseSeg) ++ pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg) ++
          pBigShareSeg) ++ pBigCtEqSeg) ++ pBigReleasedSeg) ++ pBigHashSeg) ++ pBigMacSeg) ++ pBigFenceSeg)
            ++ pBigLockSeg) ++ pBigMarkSeg) ++ pBigAssertSeg) ++ pBigSwitchSeg)) (seg := pBigAuthSeg) (a :=
              105)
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
        pBigSwitchSeg_length]
      omega)
    (by rw [pBigAuthSeg_length]; exact hk)

/-- The form of `p_big` at body index `109 + k` is the `k`-th form of its segment. -/
theorem pBigS_tail {k : Nat} (hk : k < 1) :
    pBigS[109 + k]? = pBigTailSeg[k]? :=
  getElem?_chainFrom (R :=
    []
    ) (pre := (((((((((((((((((((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg) ++
      pBigAllocFailSeg) ++ pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg) ++ pBigQuarantineSeg) ++
        pBigEraseSeg) ++ pBigPersistSeg) ++ pBigProtectSeg) ++ pBigRevokeSeg) ++ pBigGrantSeg) ++
          pBigShareSeg) ++ pBigCtEqSeg) ++ pBigReleasedSeg) ++ pBigHashSeg) ++ pBigMacSeg) ++ pBigFenceSeg)
            ++ pBigLockSeg) ++ pBigMarkSeg) ++ pBigAssertSeg) ++ pBigSwitchSeg) ++ pBigAuthSeg)) (seg :=
              pBigTailSeg) (a := 109)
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
        pBigAuthSeg_length]
      omega)
    (by rw [pBigTailSeg_length]; exact hk)

end Gabbro.Core.Goal.M1
