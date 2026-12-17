module

public import Core.Trusted.Proofs.K3.M1.PBig.BigS.FactsGen

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Encodability and jump targets of `bigTemplate` (assignment K3-W4), by membership in the
  segment templates: a generic pair-segment lemma (the guard, the one jump, the operation lists
  supplied per segment), the guard lemma, and the literal segments. `bigJumpTargets` lists every
  jump target numeral; no call site is among them.
-/

/-- Every jump target numeral of `bigTemplate`. -/
def bigJumpTargets : List Nat :=
  [9, 66, 71, 75, 93, 95, 122, 124, 148, 150, 168, 170, 190, 192, 212, 214, 235, 237, 257,
   259, 282, 284, 303, 305, 328, 330, 374, 378, 408, 410]

/-- No call site is a jump target. -/
theorem bigCallTable_avoid {a n : Nat} (hp : (a, n) ∈ bigCallTable) :
    ∀ t ∈ bigJumpTargets, a ≠ t := by
  intro t ht
  simp only [bigCallTable, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  simp only [bigJumpTargets, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp <;> injection hp with h1 h2 <;> subst h1 <;>
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [bigOffBranch, bigOffCryptoWrap, bigOffAllocFree1, bigOffAllocFail, bigOffAccess, bigOffSwap,
      bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist, bigOffProtect,
      bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased, bigOffHash,
      bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert, bigOffSwitch,
      bigOffAuth, bigOffTail] <;> omega

theorem bigAccessMem_facts : PairListFacts bigAccessMem := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  intro y hy
  simp only [bigAccessMem, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, S.Mem.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, S.Mem.encodable, decide_eq_true_eq] <;> omega

/-- Facts of the `Swap` memory operations. -/
theorem bigSwapMem_facts : PairListFacts bigSwapMem := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  intro y hy
  simp only [bigSwapMem, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, S.Mem.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, S.Mem.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]

/-- Facts of the pair store. -/
theorem bigPairStore_facts : PairListFacts bigPairStore := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  intro y hy
  simp only [bigPairStore, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, S.Mem.encodable, decide_eq_true_eq] <;> omega

/-- Facts of the `Mac` memory operations. -/
theorem bigMacMem_facts : PairListFacts bigMacMem := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  intro y hy
  simp only [bigMacMem, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]

/-- Facts of the `Branch` segment: both jumps target `off + 9`. -/
theorem bigBranchSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigBranchSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 9) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 9) := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  simp only [bigBranchSegT, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => ?_⟩
    · simp only [S.SInstr.encodable]
    · injection ht with _ ht'
      exact ht'.symm
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => ?_, fun cc t ht => by injection ht⟩
    · simp only [S.SInstr.encodable]
    · injection ht with ht'
      exact ht'.symm
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]

/-- Facts of an `AllocFree` segment. -/
theorem bigAllocFreeSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigAllocFreeSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 20 + ([] : List (S.SInstr × Option S.SOp)).length +
      ([] : List (S.SInstr × Option S.SOp)).length) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 18 +
      ([] : List (S.SInstr × Option S.SOp)).length +
      ([] : List (S.SInstr × Option S.SOp)).length) :=
  pairSegT_facts (by intro y hy; simp only [List.not_mem_nil] at hy)
    (by intro y hy; simp only [List.not_mem_nil] at hy) hx

/-- Facts of the `Access` segment. -/
theorem bigAccessSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigAccessSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 20 + bigAccessMem.length) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 18 + bigAccessMem.length) :=
  pairSegT_facts bigAccessMem_facts
    (by intro y hy; simp only [List.not_mem_nil] at hy) hx

/-- Facts of the `Swap` segment. -/
theorem bigSwapSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigSwapSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 20 + bigSwapMem.length) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 18 + bigSwapMem.length) :=
  pairSegT_facts bigSwapMem_facts
    (by intro y hy; simp only [List.not_mem_nil] at hy) hx

/-- Facts of the `Quarantine` segment. -/
theorem bigQuarantineSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigQuarantineSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 19 + bigPairStore.length + 1) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 17 + bigPairStore.length + 1) :=
  opSegT_facts bigPairStore_facts (by
    intro y hy
    have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    rcases hy with rfl
    exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega,
      fun t ht => by injection ht, fun cc t ht => by injection ht⟩) hx

/-- Facts of the `Erase` segment. -/
theorem bigEraseSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigEraseSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 20 + bigPairStore.length) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 18 + bigPairStore.length) :=
  pairSegT_facts bigPairStore_facts
    (by intro y hy; simp only [List.not_mem_nil] at hy) hx

/-- Facts of the `Persist` segment. -/
theorem bigPersistSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigPersistSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 20 + 3) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 18 + 3) :=
  pairSegT_facts (by
    intro y hy
    have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega,
        fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    · exact ⟨by simp only [S.SInstr.encodable, S.Mem.encodable, decide_eq_true_eq] <;> omega,
        fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    · exact ⟨by simp only [S.SInstr.encodable, S.Mem.encodable, decide_eq_true_eq] <;> omega,
        fun t ht => by injection ht, fun cc t ht => by injection ht⟩)
    (by intro y hy; simp only [List.not_mem_nil] at hy) hx

/-- Facts of the `Protect` segment. -/
theorem bigProtectSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigProtectSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 19 + bigPairStore.length + 1) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 17 + bigPairStore.length + 1) :=
  opSegT_facts bigPairStore_facts (by
    intro y hy
    have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    rcases hy with rfl
    exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega,
      fun t ht => by injection ht, fun cc t ht => by injection ht⟩) hx

/-- Facts of the `Revoke` segment. -/
theorem bigRevokeSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigRevokeSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 19 + bigPairStore.length + 4) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 17 + bigPairStore.length + 4) :=
  opSegT_facts bigPairStore_facts (by
    intro y hy
    have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega,
        fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    · exact ⟨by simp only [S.SInstr.encodable],
        fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega,
        fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    · exact ⟨by simp only [S.SInstr.encodable],
        fun t ht => by injection ht, fun cc t ht => by injection ht⟩) hx

/-- Facts of the `Grant` segment. -/
theorem bigGrantSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigGrantSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 19 + ([] : List (S.SInstr × Option S.SOp)).length + 2) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 17 +
      ([] : List (S.SInstr × Option S.SOp)).length + 2) :=
  pageSegT_facts (by intro y hy; simp only [List.not_mem_nil] at hy) (by
    intro y hy
    have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega,
        fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega,
        fun t ht => by injection ht, fun cc t ht => by injection ht⟩) hx

/-- Facts of the `Share` segment. -/
theorem bigShareSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigShareSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 19 + ([] : List (S.SInstr × Option S.SOp)).length + 6) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 17 +
      ([] : List (S.SInstr × Option S.SOp)).length + 6) :=
  pageSegT_facts (by intro y hy; simp only [List.not_mem_nil] at hy) (by
    intro y hy
    have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega,
        fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega,
        fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega,
        fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    · exact ⟨by simp only [S.SInstr.encodable],
        fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega,
        fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    · exact ⟨by simp only [S.SInstr.encodable],
        fun t ht => by injection ht, fun cc t ht => by injection ht⟩) hx

/-- Facts of the `Mac` segment. -/
theorem bigMacSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigMacSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 20 + bigMacMem.length) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 18 + bigMacMem.length) :=
  pairSegT_facts bigMacMem_facts
    (by intro y hy; simp only [List.not_mem_nil] at hy) hx

end Gabbro.Core.Goal.M1
