module

public import Core.Trusted.Proofs.K3.M1.BigS.Facts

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
  [9, 28, 53, 55, 78, 80, 97, 116, 117, 137, 138, 158, 159, 178, 179, 199, 200, 222, 246,
   264, 265, 280, 281, 287, 288, 293, 294, 300, 301, 306, 307, 343, 345]

/-- No call site is a jump target. -/
theorem bigCallTable_avoid {a n : Nat} (hp : (a, n) ∈ bigCallTable) :
    ∀ t ∈ bigJumpTargets, a ≠ t := by
  intro t ht
  simp only [bigCallTable, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  simp only [bigJumpTargets, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp <;> injection hp with h1 h2 <;> subst h1 <;>
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [bigOffBranch, bigOffAllocFree1, bigOffAllocFail, bigOffAccess, bigOffSwap,
      bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist, bigOffProtect,
      bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased, bigOffHash,
      bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert, bigOffSwitch,
      bigOffAuth, bigOffTail] <;> omega

/-- The guard instructions are encodable. -/
theorem bigGuard_encodable {f : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigGuard f) : x.1.encodable = true := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  simp only [bigGuard, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega

/-- The guard's conditional jumps target `f`, and it holds no unconditional jump. -/
theorem bigGuard_jumps {f : Nat} {x : S.SInstr × Option S.SOp} (hx : x ∈ bigGuard f) :
    (∀ t, x.1 = S.SInstr.jmp t → t = f) ∧ (∀ cc t, x.1 = S.SInstr.jcc cc t → t = f) := by
  simp only [bigGuard, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
  · exact ⟨fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
  · exact ⟨fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
  · refine ⟨fun t ht => by injection ht with ht'; cases ht', fun cc t ht => ?_⟩
    injection ht with ht'
    exact ht'.symm
  · exact ⟨fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
  · exact ⟨fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
  · refine ⟨fun t ht => by injection ht with ht'; cases ht', fun cc t ht => ?_⟩
    injection ht with ht'
    exact ht'.symm
  · exact ⟨fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
  · exact ⟨fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
  · refine ⟨fun t ht => by injection ht with ht'; cases ht', fun cc t ht => ?_⟩
    injection ht with ht'
    exact ht'.symm

/-- The facts supplied for each operation list of a pair segment. -/
def PairListFacts (l : List (S.SInstr × Option S.SOp)) : Prop :=
  ∀ y ∈ l, y.1.encodable = true ∧ (∀ t, y.1 ≠ S.SInstr.jmp t) ∧
    ∀ cc t, y.1 ≠ S.SInstr.jcc cc t

/-- Encodability and jump targets of a pair segment, from the facts of its operation lists: the
    only unconditional jump is the segment's own (to its tail), the only conditional jumps are
    the guard's (to its failure path). -/
theorem pairSegT_facts {off label kind purpose : Nat}
    {memOps failOps tailOps : List (S.SInstr × Option S.SOp)}
    (hmem : PairListFacts memOps) (hfail : PairListFacts failOps)
    (htail : PairListFacts tailOps) {x : S.SInstr × Option S.SOp}
    (hx : x ∈ pairSegT off label kind purpose memOps failOps tailOps) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 16 + memOps.length + failOps.length) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 16 + memOps.length) := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  simp only [pairSegT, List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | hxg | rfl | hxm | rfl | hxf | hxt | rfl
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable]
  · refine ⟨bigGuard_encodable hxg, fun t ht => ?_, fun cc t ht => ?_⟩
    · simp only [bigGuard, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hxg
      rcases hxg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (injection ht with ht'; cases ht')
    · exact (bigGuard_jumps hxg).2 cc t ht
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable]
  · exact ⟨(hmem x hxm).1, fun t ht => (hmem x hxm).2.1 t ht,
      fun cc t ht => (hmem x hxm).2.2 cc t ht⟩
  · refine ⟨?_, fun t ht => ?_, fun cc t ht => by injection ht with ht'; cases ht'⟩
    · simp only [S.SInstr.encodable]
    · injection ht with ht'
      exact ht'.symm
  · exact ⟨(hfail x hxf).1, fun t ht => (hfail x hxf).2.1 t ht,
      fun cc t ht => (hfail x hxf).2.2 cc t ht⟩
  · exact ⟨(htail x hxt).1, fun t ht => (htail x hxt).2.1 t ht,
      fun cc t ht => (htail x hxt).2.2 cc t ht⟩
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega

/-- Facts of the `Access` memory operations. -/
theorem bigAccessMem_facts : PairListFacts bigAccessMem := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  intro y hy
  simp only [bigAccessMem, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, S.Mem.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, S.Mem.encodable, decide_eq_true_eq] <;> omega

/-- Facts of the `Access` failure path. -/
theorem bigAccessFail_facts : PairListFacts bigAccessFail := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  intro y hy
  simp only [bigAccessFail, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega

/-- Facts of the `Swap` memory operations. -/
theorem bigSwapMem_facts : PairListFacts bigSwapMem := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  intro y hy
  simp only [bigSwapMem, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, S.Mem.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, S.Mem.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable]

/-- Facts of the `Swap` failure path. -/
theorem bigSwapFail_facts : PairListFacts bigSwapFail := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  intro y hy
  simp only [bigSwapFail, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega

/-- Facts of the pair store. -/
theorem bigPairStore_facts : PairListFacts bigPairStore := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  intro y hy
  simp only [bigPairStore, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, S.Mem.encodable, decide_eq_true_eq] <;> omega

/-- Facts of the pair failure path. -/
theorem bigPairFail_facts : PairListFacts bigPairFail := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  intro y hy
  simp only [bigPairFail, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
  rcases hy with rfl
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega

/-- Facts of the `Mac` memory operations. -/
theorem bigMacMem_facts : PairListFacts bigMacMem := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  intro y hy
  simp only [bigMacMem, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, S.Mem.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, S.Mem.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable]

/-- Facts of the `Mac` failure path. -/
theorem bigMacFail_facts : PairListFacts bigMacFail := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  intro y hy
  simp only [bigMacFail, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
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
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => ?_⟩
    · simp only [S.SInstr.encodable]
    · injection ht with ht'
      exact ht'.symm
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => ?_, fun cc t ht => by injection ht with ht'; cases ht'⟩
    · simp only [S.SInstr.encodable]
    · injection ht with ht'
      exact ht'.symm
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    simp only [S.SInstr.encodable]

/-- Facts of an `AllocFree` segment. -/
theorem bigAllocFreeSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigAllocFreeSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 16 + ([] : List (S.SInstr × Option S.SOp)).length +
      ([] : List (S.SInstr × Option S.SOp)).length) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 16 +
      ([] : List (S.SInstr × Option S.SOp)).length) :=
  pairSegT_facts (by intro y hy; simp only [List.not_mem_nil] at hy)
    (by intro y hy; simp only [List.not_mem_nil] at hy)
    (by intro y hy; simp only [List.not_mem_nil] at hy) hx

/-- Facts of the `Access` segment. -/
theorem bigAccessSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigAccessSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 16 + bigAccessMem.length + bigAccessFail.length) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 16 + bigAccessMem.length) :=
  pairSegT_facts bigAccessMem_facts bigAccessFail_facts
    (by intro y hy; simp only [List.not_mem_nil] at hy) hx

/-- Facts of the `Swap` segment. -/
theorem bigSwapSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigSwapSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 16 + bigSwapMem.length + bigSwapFail.length) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 16 + bigSwapMem.length) :=
  pairSegT_facts bigSwapMem_facts bigSwapFail_facts
    (by intro y hy; simp only [List.not_mem_nil] at hy) hx

/-- Facts of the `Quarantine` segment. -/
theorem bigQuarantineSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigQuarantineSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 16 + bigPairStore.length + bigPairFail.length) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 16 + bigPairStore.length) :=
  pairSegT_facts bigPairStore_facts bigPairFail_facts (by
    intro y hy
    have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    rcases hy with rfl
    exact ⟨by simp only [S.SInstr.encodable], fun t ht => by injection ht with ht'; cases ht',
      fun cc t ht => by injection ht with ht'; cases ht'⟩) hx

/-- Facts of the `Erase` segment. -/
theorem bigEraseSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigEraseSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 16 + bigPairStore.length + bigPairFail.length) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 16 + bigPairStore.length) :=
  pairSegT_facts bigPairStore_facts bigPairFail_facts
    (by intro y hy; simp only [List.not_mem_nil] at hy) hx

/-- Facts of the `Persist` segment. -/
theorem bigPersistSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigPersistSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 16 + 3 + bigPairFail.length) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 16 + 3) :=
  pairSegT_facts (by
    intro y hy
    have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega,
        fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    · exact ⟨by simp only [S.SInstr.encodable, S.Mem.encodable, decide_eq_true_eq] <;> omega,
        fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    · exact ⟨by simp only [S.SInstr.encodable, S.Mem.encodable, decide_eq_true_eq] <;> omega,
        fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩)
    bigPairFail_facts (by intro y hy; simp only [List.not_mem_nil] at hy) hx

/-- Facts of the `Protect` segment. -/
theorem bigProtectSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigProtectSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 16 + bigPairStore.length + bigPairFail.length) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 16 + bigPairStore.length) :=
  pairSegT_facts bigPairStore_facts bigPairFail_facts (by
    intro y hy
    have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    rcases hy with rfl
    exact ⟨by simp only [S.SInstr.encodable], fun t ht => by injection ht with ht'; cases ht',
      fun cc t ht => by injection ht with ht'; cases ht'⟩) hx

/-- Facts of the `Revoke` segment. -/
theorem bigRevokeSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigRevokeSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 16 + bigPairStore.length + bigPairFail.length) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 16 + bigPairStore.length) :=
  pairSegT_facts bigPairStore_facts bigPairFail_facts (by
    intro y hy
    have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega,
        fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    · exact ⟨by simp only [S.SInstr.encodable],
        fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega,
        fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    · exact ⟨by simp only [S.SInstr.encodable],
        fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩) hx

/-- Facts of the `Grant` segment. -/
theorem bigGrantSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigGrantSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 16 + 1) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 16 + 1) :=
  pairSegT_facts (by
    intro y hy
    have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    rcases hy with rfl
    exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega,
      fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩)
    (by intro y hy; simp only [List.not_mem_nil] at hy) (by
    intro y hy
    have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega,
        fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    · exact ⟨by simp only [S.SInstr.encodable],
        fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega,
        fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega,
        fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega,
        fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩
    · exact ⟨by simp only [S.SInstr.encodable],
        fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩) hx

/-- Facts of the `Share` segment. -/
theorem bigShareSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigShareSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 16 + 1) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 16 + 1) :=
  pairSegT_facts (by
    intro y hy
    have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    rcases hy with rfl
    exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega,
      fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩)
    (by intro y hy; simp only [List.not_mem_nil] at hy) (by
    intro y hy
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hy
    rcases hy with rfl
    exact ⟨by simp only [S.SInstr.encodable],
      fun t ht => by injection ht with ht'; cases ht', fun cc t ht => by injection ht with ht'; cases ht'⟩) hx

/-- Facts of the `Mac` segment. -/
theorem bigMacSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigMacSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 16 + bigMacMem.length + bigMacFail.length) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 16 + bigMacMem.length) :=
  pairSegT_facts bigMacMem_facts bigMacFail_facts
    (by intro y hy; simp only [List.not_mem_nil] at hy) hx

end Gabbro.Core.Goal.M1
