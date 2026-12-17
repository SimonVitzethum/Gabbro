module

public import Core.Trusted.Proofs.K3.M1.PBig.BigS.Facts3

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The facts of the whole template `bigTemplate` (assignment K3-W4): assembling the segment
  facts over the segment list.
-/

/-- The facts of the whole template: every instruction is encodable and every jump targets a
    numeral of `bigJumpTargets`. -/
theorem bigTemplate_facts {x : S.SInstr × Option S.SOp} (hx : x ∈ bigTemplate) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t ∈ bigJumpTargets) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t ∈ bigJumpTargets) := by
  have eBranch : bigOffBranch = 0 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eCryptoWrap : bigOffCryptoWrap = 12 := rfl
  have eAllocFree1 : bigOffAllocFree1 = 12 := rfl
  have eAllocFail : bigOffAllocFail = 29 := rfl
  have eAccess : bigOffAccess = 34 := rfl
  have eSwap : bigOffSwap = 56 := rfl
  have eAllocFree2 : bigOffAllocFree2 = 81 := rfl
  have eQuarantine : bigOffQuarantine = 98 := rfl
  have eErase : bigOffErase = 119 := rfl
  have ePersist : bigOffPersist = 139 := rfl
  have eProtect : bigOffProtect = 160 := rfl
  have eRevoke : bigOffRevoke = 181 := rfl
  have eGrant : bigOffGrant = 205 := rfl
  have eShare : bigOffShare = 229 := rfl
  have eCtEq : bigOffCtEq = 248 := rfl
  have eReleased : bigOffReleased = 313 := rfl
  have eHash : bigOffHash = 320 := rfl
  have eMac : bigOffMac = 323 := rfl
  have eFence : bigOffFence = 346 := rfl
  have eLock : bigOffLock = 347 := rfl
  have eMark : bigOffMark = 350 := rfl
  have eAssert : bigOffAssert = 352 := rfl
  have eSwitch : bigOffSwitch = 354 := rfl
  have eAuth : bigOffAuth = 372 := rfl
  have eTail : bigOffTail = 384 := rfl
  have lAccessMem : bigAccessMem.length = 3 := rfl
  have lAccessFail : bigAccessFail.length = 2 := rfl
  have lSwapMem : bigSwapMem.length = 6 := rfl
  have lSwapFail : bigSwapFail.length = 2 := rfl
  have lPairStore : bigPairStore.length = 2 := rfl
  have lPairFail : bigPairFail.length = 1 := rfl
  have lMacMem : bigMacMem.length = 2 := rfl
  have lMacFail : bigMacFail.length = 1 := rfl
  have lNil : ([] : List (S.SInstr × Option S.SOp)).length = 0 := rfl
  simp only [bigTemplate, bigSegList, List.flatten_cons, List.mem_append, or_assoc,
    List.flatten_nil, List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx |
    hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
  · exact ⟨(bigBranchSegT_facts hx).1, fun t ht => by
      have h := (bigBranchSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false]
      omega,
    fun cc t ht => by
      have h := (bigBranchSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false]
      omega⟩
  · exact ⟨(bigCryptoWrapSegT_facts hx).1, fun t ht => by
      have h := (bigCryptoWrapSegT_facts hx).2.1 t ht
      rcases h with rfl | rfl | rfl <;>
        simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false] <;> omega,
    fun cc t ht => by
      have h := (bigCryptoWrapSegT_facts hx).2.2 cc t ht
      rcases h with rfl | rfl | rfl <;>
        simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false] <;> omega⟩
  · exact ⟨(bigAllocFreeSegT_facts hx).1, fun t ht => by
      have h := (bigAllocFreeSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, List.length_nil] <;> omega,
    fun cc t ht => by
      have h := (bigAllocFreeSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, List.length_nil] <;> omega⟩
  · exact ⟨(bigAllocFailSegT_facts hx).1, fun t ht => ((bigAllocFailSegT_facts hx).2.1 t ht).elim,
      fun cc t ht => ((bigAllocFailSegT_facts hx).2.2 cc t ht).elim⟩
  · exact ⟨(bigAccessSegT_facts hx).1, fun t ht => by
      have h := (bigAccessSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigAccessMem, bigAccessFail, List.length_cons,
        List.length_nil] <;> omega,
    fun cc t ht => by
      have h := (bigAccessSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigAccessMem, List.length_cons, List.length_nil] <;>
        omega⟩
  · exact ⟨(bigSwapSegT_facts hx).1, fun t ht => by
      have h := (bigSwapSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigSwapMem, bigSwapFail, List.length_cons,
        List.length_nil] <;> omega,
    fun cc t ht => by
      have h := (bigSwapSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigSwapMem, List.length_cons, List.length_nil] <;>
        omega⟩
  · exact ⟨(bigAllocFreeSegT_facts hx).1, fun t ht => by
      have h := (bigAllocFreeSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, List.length_nil] <;> omega,
    fun cc t ht => by
      have h := (bigAllocFreeSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, List.length_nil] <;> omega⟩
  · exact ⟨(bigQuarantineSegT_facts hx).1, fun t ht => by
      have h := (bigQuarantineSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigPairStore, bigPairFail, List.length_cons,
        List.length_nil] <;> omega,
    fun cc t ht => by
      have h := (bigQuarantineSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigPairStore, List.length_cons, List.length_nil] <;>
        omega⟩
  · exact ⟨(bigEraseSegT_facts hx).1, fun t ht => by
      have h := (bigEraseSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigPairStore, bigPairFail, List.length_cons,
        List.length_nil] <;> omega,
    fun cc t ht => by
      have h := (bigEraseSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigPairStore, List.length_cons, List.length_nil] <;>
        omega⟩
  · exact ⟨(bigPersistSegT_facts hx).1, fun t ht => by
      have h := (bigPersistSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigPairFail, List.length_cons, List.length_nil] <;>
        omega,
    fun cc t ht => by
      have h := (bigPersistSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] <;> omega⟩
  · exact ⟨(bigProtectSegT_facts hx).1, fun t ht => by
      have h := (bigProtectSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigPairStore, bigPairFail, List.length_cons,
        List.length_nil] <;> omega,
    fun cc t ht => by
      have h := (bigProtectSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigPairStore, List.length_cons, List.length_nil] <;>
        omega⟩
  · exact ⟨(bigRevokeSegT_facts hx).1, fun t ht => by
      have h := (bigRevokeSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigPairStore, bigPairFail, List.length_cons,
        List.length_nil] <;> omega,
    fun cc t ht => by
      have h := (bigRevokeSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigPairStore, List.length_cons, List.length_nil] <;>
        omega⟩
  · exact ⟨(bigGrantSegT_facts hx).1, fun t ht => by
      have h := (bigGrantSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, List.length_nil] <;> omega,
    fun cc t ht => by
      have h := (bigGrantSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, List.length_nil] <;> omega⟩
  · exact ⟨(bigShareSegT_facts hx).1, fun t ht => by
      have h := (bigShareSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, List.length_nil] <;> omega,
    fun cc t ht => by
      have h := (bigShareSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, List.length_nil] <;> omega⟩
  · exact ⟨(bigCtEqSegT_facts hx).1, fun t ht => by
      have h := (bigCtEqSegT_facts hx).2.1 t ht
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false] <;> omega,
    fun cc t ht => by
      have h := (bigCtEqSegT_facts hx).2.2 cc t ht
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false] <;> omega⟩
  · exact ⟨(bigReleasedSegT_facts hx).1,
      fun t ht => ((bigReleasedSegT_facts hx).2.1 t ht).elim,
      fun cc t ht => ((bigReleasedSegT_facts hx).2.2 cc t ht).elim⟩
  · exact ⟨(bigHashSegT_facts hx).1, fun t ht => ((bigHashSegT_facts hx).2.1 t ht).elim,
      fun cc t ht => ((bigHashSegT_facts hx).2.2 cc t ht).elim⟩
  · exact ⟨(bigMacSegT_facts hx).1, fun t ht => by
      have h := (bigMacSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigMacMem, bigMacFail, List.length_cons,
        List.length_nil] <;> omega,
    fun cc t ht => by
      have h := (bigMacSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigMacMem, List.length_cons, List.length_nil] <;>
        omega⟩
  · exact ⟨(bigFenceSegT_facts hx).1, fun t ht => ((bigFenceSegT_facts hx).2.1 t ht).elim,
      fun cc t ht => ((bigFenceSegT_facts hx).2.2 cc t ht).elim⟩
  · exact ⟨(bigLockSegT_facts hx).1, fun t ht => ((bigLockSegT_facts hx).2.1 t ht).elim,
      fun cc t ht => ((bigLockSegT_facts hx).2.2 cc t ht).elim⟩
  · exact ⟨(bigMarkSegT_facts hx).1, fun t ht => ((bigMarkSegT_facts hx).2.1 t ht).elim,
      fun cc t ht => ((bigMarkSegT_facts hx).2.2 cc t ht).elim⟩
  · exact ⟨(bigAssertSegT_facts hx).1, fun t ht => ((bigAssertSegT_facts hx).2.1 t ht).elim,
      fun cc t ht => ((bigAssertSegT_facts hx).2.2 cc t ht).elim⟩
  · exact ⟨(bigSwitchSegT_facts hx).1, fun t ht => ((bigSwitchSegT_facts hx).2.1 t ht).elim,
      fun cc t ht => ((bigSwitchSegT_facts hx).2.2 cc t ht).elim⟩
  · exact ⟨(bigAuthSegT_facts hx).1, fun t ht => ((bigAuthSegT_facts hx).2.1 t ht).elim,
      fun cc t ht => ((bigAuthSegT_facts hx).2.2 cc t ht).elim⟩
  · exact ⟨(bigTailSegT_facts hx).1, fun t ht => ((bigTailSegT_facts hx).2.1 t ht).elim,
      fun cc t ht => ((bigTailSegT_facts hx).2.2 cc t ht).elim⟩

end Gabbro.Core.Goal.M1
