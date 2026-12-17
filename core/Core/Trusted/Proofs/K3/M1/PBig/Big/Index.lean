module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.Code

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Segment index facts of `p_big` (assignment K3-W3), first part: the length of every
  segment and the form at every body index of the first nine segments. The appends of
  `pBigS` associate to the left, so a segment is peeled out of the chain by
  `getElem?_chainFrom`, proved by induction on the suffix list.
-/

/-- The length of `pBigBranchSeg`. -/
theorem pBigBranchSeg_length : pBigBranchSeg.length = 4 := by
  simp only [pBigBranchSeg, List.length_cons, List.length_nil]

/-- The length of `pBigCryptoWrapSeg`. -/
theorem pBigCryptoWrapSeg_length : pBigCryptoWrapSeg.length = 18 := by
  simp only [pBigCryptoWrapSeg, List.length_cons, List.length_nil]

/-- The length of `pBigAllocFreeSeg`. -/
theorem pBigAllocFreeSeg_length {ok next : Nat} : (pBigAllocFreeSeg ok next).length = 5 := by
  simp only [pBigAllocFreeSeg, List.length_cons, List.length_nil]

/-- The length of `pBigAllocFailSeg`. -/
theorem pBigAllocFailSeg_length : pBigAllocFailSeg.length = 2 := by
  simp only [pBigAllocFailSeg, List.length_cons, List.length_nil]

/-- The length of `pBigAccessSeg`. -/
theorem pBigAccessSeg_length : pBigAccessSeg.length = 9 := by
  simp only [pBigAccessSeg, allocPairBody, List.length_cons, List.length_nil]

/-- The length of `pBigSwapSeg`. -/
theorem pBigSwapSeg_length : pBigSwapSeg.length = 9 := by
  simp only [pBigSwapSeg, allocPairBody, List.length_cons, List.length_nil]

/-- The length of `pBigQuarantineSeg`. -/
theorem pBigQuarantineSeg_length : pBigQuarantineSeg.length = 8 := by
  simp only [pBigQuarantineSeg, allocOpBody, List.length_cons, List.length_nil]

/-- The length of `pBigEraseSeg`. -/
theorem pBigEraseSeg_length : pBigEraseSeg.length = 9 := by
  simp only [pBigEraseSeg, allocPairBody, List.length_cons, List.length_nil]

/-- The length of `pBigPersistSeg`. -/
theorem pBigPersistSeg_length : pBigPersistSeg.length = 9 := by
  simp only [pBigPersistSeg, allocPairBody, List.length_cons, List.length_nil]

/-- The length of `pBigProtectSeg`. -/
theorem pBigProtectSeg_length : pBigProtectSeg.length = 8 := by
  simp only [pBigProtectSeg, allocOpBody, List.length_cons, List.length_nil]

/-- The length of `pBigRevokeSeg`. -/
theorem pBigRevokeSeg_length : pBigRevokeSeg.length = 8 := by
  simp only [pBigRevokeSeg, allocOpBody, List.length_cons, List.length_nil]

/-- The length of `pBigGrantSeg`. -/
theorem pBigGrantSeg_length : pBigGrantSeg.length = 6 := by
  simp only [pBigGrantSeg, List.length_cons, List.length_nil]

/-- The length of `pBigShareSeg`. -/
theorem pBigShareSeg_length : pBigShareSeg.length = 7 := by
  simp only [pBigShareSeg, List.length_cons, List.length_nil]

/-- The length of `pBigCtEqSeg`. -/
theorem pBigCtEqSeg_length : pBigCtEqSeg.length = 16 := by
  simp only [pBigCtEqSeg, List.length_cons, List.length_nil]

/-- The length of `pBigReleasedSeg`. -/
theorem pBigReleasedSeg_length : pBigReleasedSeg.length = 1 := by
  simp only [pBigReleasedSeg, List.length_cons, List.length_nil]

/-- The length of `pBigHashSeg`. -/
theorem pBigHashSeg_length : pBigHashSeg.length = 3 := by
  simp only [pBigHashSeg, List.length_cons, List.length_nil]

/-- The length of `pBigMacSeg`. -/
theorem pBigMacSeg_length : pBigMacSeg.length = 7 := by
  simp only [pBigMacSeg, List.length_cons, List.length_nil]

/-- The length of `pBigFenceSeg`. -/
theorem pBigFenceSeg_length : pBigFenceSeg.length = 1 := by
  simp only [pBigFenceSeg, List.length_cons, List.length_nil]

/-- The length of `pBigLockSeg`. -/
theorem pBigLockSeg_length : pBigLockSeg.length = 2 := by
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

/-- Peeling a segment out of a left-nested append chain: in the chain built by appending
    the lists of `R` one by one to `pre ++ seg`, the form at offset `a + k` (where `a` is the
    length of `pre`) is the `k`-th form of `seg`. -/
theorem getElem?_chainFrom {R : List (List Stmt)} {pre seg : List Stmt} {a k : Nat}
    (hpre : pre.length = a) (hk : k < seg.length) :
    (R.foldl (· ++ ·) (pre ++ seg))[a + k]? = seg[k]? := by
  induction R generalizing pre seg a with
  | nil =>
    simp only [List.foldl_nil]
    rw [List.getElem?_append_right (by omega), hpre, Nat.add_sub_cancel_left]
  | cons r R ih =>
    have h := ih (pre := pre) (seg := seg ++ r) (a := a) hpre (by
      simp only [List.length_append]
      omega)
    simp only [List.foldl_cons]
    rw [List.append_assoc, h, List.getElem?_append_left hk]

/-- The form of `p_big` at body index `0 + k` is the `k`-th form of its segment. -/
theorem pBigS_branch {k : Nat} (hk : k < 4) :
    pBigS[0 + k]? = pBigBranchSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigCryptoWrapSeg,
      pBigAllocFreeSeg (pBigBase + 26) (pBigBase + 27),
      pBigAllocFailSeg,
      pBigAccessSeg,
      pBigSwapSeg,
      pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52),
      pBigQuarantineSeg,
      pBigEraseSeg,
      pBigPersistSeg,
      pBigProtectSeg,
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
    ) (pre := ([] : List Stmt)) (seg := pBigBranchSeg) (a := 0)
    rfl
    (by rw [pBigBranchSeg_length]; exact hk)

/-- The form of `p_big` at body index `4 + k` is the `k`-th form of its segment. -/
theorem pBigS_cryptoWrap {k : Nat} (hk : k < 18) :
    pBigS[4 + k]? = pBigCryptoWrapSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigAllocFreeSeg (pBigBase + 26) (pBigBase + 27),
      pBigAllocFailSeg,
      pBigAccessSeg,
      pBigSwapSeg,
      pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52),
      pBigQuarantineSeg,
      pBigEraseSeg,
      pBigPersistSeg,
      pBigProtectSeg,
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
    ) (pre := pBigBranchSeg) (seg := pBigCryptoWrapSeg) (a := 4)
    (by
      simp only [List.length_append,
        pBigBranchSeg_length])
    (by rw [pBigCryptoWrapSeg_length]; exact hk)

/-- The form of `p_big` at body index `22 + k` is the `k`-th form of its segment. -/
theorem pBigS_allocFree1 {k : Nat} (hk : k < 5) :
    pBigS[22 + k]? = (pBigAllocFreeSeg (pBigBase + 26) (pBigBase + 27))[k]? :=
  getElem?_chainFrom (R :=
    [pBigAllocFailSeg,
      pBigAccessSeg,
      pBigSwapSeg,
      pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52),
      pBigQuarantineSeg,
      pBigEraseSeg,
      pBigPersistSeg,
      pBigProtectSeg,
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
    ) (pre := (pBigBranchSeg ++ pBigCryptoWrapSeg)) (seg := pBigAllocFreeSeg (pBigBase + 26) (pBigBase + 27)) (a := 22)
    (by
      simp only [List.length_append,
        pBigBranchSeg_length,
        pBigCryptoWrapSeg_length])
    (by rw [pBigAllocFreeSeg_length]; exact hk)

/-- The form of `p_big` at body index `27 + k` is the `k`-th form of its segment. -/
theorem pBigS_allocFail {k : Nat} (hk : k < 2) :
    pBigS[27 + k]? = pBigAllocFailSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigAccessSeg,
      pBigSwapSeg,
      pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52),
      pBigQuarantineSeg,
      pBigEraseSeg,
      pBigPersistSeg,
      pBigProtectSeg,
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
    ) (pre := ((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg (pBigBase + 26) (pBigBase + 27))) (seg :=
        pBigAllocFailSeg) (a := 27)
    (by
      simp only [List.length_append,
        pBigBranchSeg_length,
        pBigCryptoWrapSeg_length,
        pBigAllocFreeSeg_length])
    (by rw [pBigAllocFailSeg_length]; exact hk)

/-- The form of `p_big` at body index `29 + k` is the `k`-th form of its segment. -/
theorem pBigS_access {k : Nat} (hk : k < 9) :
    pBigS[29 + k]? = pBigAccessSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigSwapSeg,
      pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52),
      pBigQuarantineSeg,
      pBigEraseSeg,
      pBigPersistSeg,
      pBigProtectSeg,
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
    ) (pre := (((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg (pBigBase + 26) (pBigBase + 27)) ++
        pBigAllocFailSeg)) (seg :=
      pBigAccessSeg) (a := 29)
    (by
      simp only [List.length_append,
        pBigBranchSeg_length,
        pBigCryptoWrapSeg_length,
        pBigAllocFreeSeg_length,
        pBigAllocFailSeg_length])
    (by rw [pBigAccessSeg_length]; exact hk)

/-- The form of `p_big` at body index `38 + k` is the `k`-th form of its segment. -/
theorem pBigS_swap {k : Nat} (hk : k < 9) :
    pBigS[38 + k]? = pBigSwapSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52),
      pBigQuarantineSeg,
      pBigEraseSeg,
      pBigPersistSeg,
      pBigProtectSeg,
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
    ) (pre := ((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg (pBigBase + 26) (pBigBase + 27)) ++
        pBigAllocFailSeg) ++
      pBigAccessSeg)) (seg := pBigSwapSeg) (a := 38)
    (by
      simp only [List.length_append,
        pBigBranchSeg_length,
        pBigCryptoWrapSeg_length,
        pBigAllocFreeSeg_length,
        pBigAllocFailSeg_length,
        pBigAccessSeg_length])
    (by rw [pBigSwapSeg_length]; exact hk)

/-- The form of `p_big` at body index `47 + k` is the `k`-th form of its segment. -/
theorem pBigS_allocFree2 {k : Nat} (hk : k < 5) :
    pBigS[47 + k]? = (pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52))[k]? :=
  getElem?_chainFrom (R :=
    [pBigQuarantineSeg,
      pBigEraseSeg,
      pBigPersistSeg,
      pBigProtectSeg,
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
    ) (pre := (((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg (pBigBase + 26) (pBigBase + 27)) ++
        pBigAllocFailSeg) ++
      pBigAccessSeg) ++ pBigSwapSeg)) (seg := pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52)) (a := 47)
    (by
      simp only [List.length_append,
        pBigBranchSeg_length,
        pBigCryptoWrapSeg_length,
        pBigAllocFreeSeg_length,
        pBigAllocFailSeg_length,
        pBigAccessSeg_length,
        pBigSwapSeg_length])
    (by rw [pBigAllocFreeSeg_length]; exact hk)

/-- The form of `p_big` at body index `52 + k` is the `k`-th form of its segment. -/
theorem pBigS_quarantine {k : Nat} (hk : k < 8) :
    pBigS[52 + k]? = pBigQuarantineSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigEraseSeg,
      pBigPersistSeg,
      pBigProtectSeg,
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
    ) (pre := ((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg (pBigBase + 26) (pBigBase + 27)) ++
        pBigAllocFailSeg) ++
      pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52))) (seg := pBigQuarantineSeg)
          (a := 52)
    (by
      simp only [List.length_append,
        pBigBranchSeg_length,
        pBigCryptoWrapSeg_length,
        pBigAllocFreeSeg_length,
        pBigAllocFailSeg_length,
        pBigAccessSeg_length,
        pBigSwapSeg_length,
        pBigAllocFreeSeg_length])
    (by rw [pBigQuarantineSeg_length]; exact hk)

/-- The form of `p_big` at body index `60 + k` is the `k`-th form of its segment. -/
theorem pBigS_erase {k : Nat} (hk : k < 9) :
    pBigS[60 + k]? = pBigEraseSeg[k]? :=
  getElem?_chainFrom (R :=
    [pBigPersistSeg,
      pBigProtectSeg,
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
    ) (pre := (((((((pBigBranchSeg ++ pBigCryptoWrapSeg) ++ pBigAllocFreeSeg (pBigBase + 26) (pBigBase + 27)) ++
        pBigAllocFailSeg) ++
      pBigAccessSeg) ++ pBigSwapSeg) ++ pBigAllocFreeSeg (pBigBase + 51) (pBigBase + 52)) ++ pBigQuarantineSeg)) (seg
          := pBigEraseSeg) (a := 60)
    (by
      simp only [List.length_append,
        pBigBranchSeg_length,
        pBigCryptoWrapSeg_length,
        pBigAllocFreeSeg_length,
        pBigAllocFailSeg_length,
        pBigAccessSeg_length,
        pBigSwapSeg_length,
        pBigAllocFreeSeg_length,
        pBigQuarantineSeg_length])
    (by rw [pBigEraseSeg_length]; exact hk)

end Gabbro.Core.Goal.M1
