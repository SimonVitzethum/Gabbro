module

public import Core.Trusted.Proofs.K3.M1.BigS.Facts2

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Facts of the literal (non-pair) segments of `bigTemplate` and of the whole template:
  encodability everywhere, and every jump targets a numeral of `bigJumpTargets` (assignment
  K3-W4).
-/

/-- Facts of the `AllocFail` segment: encodable, no jumps. -/
theorem bigAllocFailSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigAllocFailSegT off) :
    x.1.encodable = true ∧ (∀ t, x.1 ≠ S.SInstr.jmp t) ∧
    ∀ cc t, x.1 ≠ S.SInstr.jcc cc t := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  simp only [bigAllocFailSegT, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]

/-- Facts of the `Released` segment: encodable, no jumps. -/
theorem bigReleasedSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigReleasedSegT off) :
    x.1.encodable = true ∧ (∀ t, x.1 ≠ S.SInstr.jmp t) ∧
    ∀ cc t, x.1 ≠ S.SInstr.jcc cc t := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  simp only [bigReleasedSegT, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]

/-- Facts of the `Hash` segment: encodable, no jumps. -/
theorem bigHashSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigHashSegT off) :
    x.1.encodable = true ∧ (∀ t, x.1 ≠ S.SInstr.jmp t) ∧
    ∀ cc t, x.1 ≠ S.SInstr.jcc cc t := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  simp only [bigHashSegT, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]

/-- Facts of the `Fence` segment: encodable, no jumps. -/
theorem bigFenceSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigFenceSegT off) :
    x.1.encodable = true ∧ (∀ t, x.1 ≠ S.SInstr.jmp t) ∧
    ∀ cc t, x.1 ≠ S.SInstr.jcc cc t := by
  simp only [bigFenceSegT, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact ⟨by simp only [S.SInstr.encodable], fun t ht => by injection ht,
    fun cc t ht => by injection ht⟩

/-- Facts of the `Lock` segment: encodable, no jumps. -/
theorem bigLockSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigLockSegT off) :
    x.1.encodable = true ∧ (∀ t, x.1 ≠ S.SInstr.jmp t) ∧
    ∀ cc t, x.1 ≠ S.SInstr.jcc cc t := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  simp only [bigLockSegT, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega

/-- Facts of the `Mark` segment: encodable, no jumps. -/
theorem bigMarkSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigMarkSegT off) :
    x.1.encodable = true ∧ (∀ t, x.1 ≠ S.SInstr.jmp t) ∧
    ∀ cc t, x.1 ≠ S.SInstr.jcc cc t := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  simp only [bigMarkSegT, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega

/-- Facts of the `Assert` segment: encodable, no jumps. -/
theorem bigAssertSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigAssertSegT off) :
    x.1.encodable = true ∧ (∀ t, x.1 ≠ S.SInstr.jmp t) ∧
    ∀ cc t, x.1 ≠ S.SInstr.jcc cc t := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  simp only [bigAssertSegT, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega

/-- Facts of the `Switch` segment: encodable, no jumps. -/
theorem bigSwitchSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigSwitchSegT off) :
    x.1.encodable = true ∧ (∀ t, x.1 ≠ S.SInstr.jmp t) ∧
    ∀ cc t, x.1 ≠ S.SInstr.jcc cc t := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  simp only [bigSwitchSegT, bigZeroMoves, List.mem_append, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false, or_assoc] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega

/-- Facts of the `Auth` segment: encodable, no jumps. -/
theorem bigAuthSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigAuthSegT off) :
    x.1.encodable = true ∧ (∀ t, x.1 ≠ S.SInstr.jmp t) ∧
    ∀ cc t, x.1 ≠ S.SInstr.jcc cc t := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  simp only [bigAuthSegT, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]

/-- Facts of the `Tail` segment: encodable, no jumps. -/
theorem bigTailSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigTailSegT off) :
    x.1.encodable = true ∧ (∀ t, x.1 ≠ S.SInstr.jmp t) ∧
    ∀ cc t, x.1 ≠ S.SInstr.jcc cc t := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  simp only [bigTailSegT, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]

/-- Facts of the `CtEq` segment: encodable; unconditional jumps to the six joins, conditional
    jumps to the two guard failure paths and the four guarded-operation joins. -/
theorem bigCtEqSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigCtEqSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 17 ∨ t = off + 33 ∨ t = off + 40 ∨
      t = off + 46 ∨ t = off + 53 ∨ t = off + 59) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 16 ∨ t = off + 32 ∨ t = off + 39 ∨
      t = off + 45 ∨ t = off + 52 ∨ t = off + 58) := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  simp only [bigCtEqSegT, List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false, or_assoc] at hx
  rcases hx with rfl | rfl | rfl | rfl | hg1 | rfl | rfl | rfl | rfl | rfl | rfl | hg2 |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨bigGuard_encodable hg1, fun t ht => ?_,
      fun cc t ht => Or.inl ((bigGuard_jumps hg1).2 cc t ht)⟩
    simp only [bigGuard, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg1
    rcases hg1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> injection ht
  · refine ⟨by simp only [S.SInstr.encodable], fun t ht => by injection ht,
      fun cc t ht => by injection ht⟩
  · refine ⟨by simp only [S.SInstr.encodable], fun t ht => ?_, fun cc t ht => by injection ht⟩
    injection ht with ht'
    omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨bigGuard_encodable hg2, fun t ht => ?_,
      fun cc t ht => Or.inr (Or.inl ((bigGuard_jumps hg2).2 cc t ht))⟩
    simp only [bigGuard, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg2
    rcases hg2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> injection ht
  · refine ⟨by simp only [S.SInstr.encodable], fun t ht => by injection ht,
      fun cc t ht => by injection ht⟩
  · refine ⟨by simp only [S.SInstr.encodable], fun t ht => ?_, fun cc t ht => by injection ht⟩
    injection ht with ht'
    omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => ?_⟩
    · simp only [S.SInstr.encodable]
    · injection ht with _ ht'
      omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, S.Mem.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨by simp only [S.SInstr.encodable], fun t ht => ?_, fun cc t ht => by injection ht⟩
    injection ht with ht'
    omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => ?_⟩
    · simp only [S.SInstr.encodable]
    · injection ht with _ ht'
      omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, S.Mem.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨by simp only [S.SInstr.encodable], fun t ht => ?_, fun cc t ht => by injection ht⟩
    injection ht with ht'
    omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => ?_⟩
    · simp only [S.SInstr.encodable]
    · injection ht with _ ht'
      omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, S.Mem.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨by simp only [S.SInstr.encodable], fun t ht => ?_, fun cc t ht => by injection ht⟩
    injection ht with ht'
    omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => ?_⟩
    · simp only [S.SInstr.encodable]
    · injection ht with _ ht'
      omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, S.Mem.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨by simp only [S.SInstr.encodable], fun t ht => ?_, fun cc t ht => by injection ht⟩
    injection ht with ht'
    omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega

/-- The facts of the whole template: every instruction is encodable and every jump targets a
    numeral of `bigJumpTargets`. -/
theorem bigTemplate_facts {x : S.SInstr × Option S.SOp} (hx : x ∈ bigTemplate) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t ∈ bigJumpTargets) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t ∈ bigJumpTargets) := by
  have eBranch : bigOffBranch = 0 := rfl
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
  have lMacMem : bigMacMem.length = 4 := rfl
  have lMacFail : bigMacFail.length = 2 := rfl
  simp only [bigTemplate, bigSegList, List.flatten_cons, List.mem_append, or_assoc] at hx
  rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx |
    hx | hx | hx | hx | hx | hx | hx | hx | hx
  · exact ⟨(bigBranchSegT_facts hx).1, fun t ht => by
      have h := (bigBranchSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, bigOffBranch, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] <;> omega,
    fun cc t ht => by
      have h := (bigBranchSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, bigOffBranch, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] <;> omega⟩
  · exact ⟨(bigAllocFreeSegT_facts hx).1, fun t ht => by
      have h := (bigAllocFreeSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, bigOffAllocFree1, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, List.length_nil] <;> omega,
    fun cc t ht => by
      have h := (bigAllocFreeSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, bigOffAllocFree1, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, List.length_nil] <;> omega⟩
  · exact ⟨(bigAllocFailSegT_facts hx).1, fun t ht => ((bigAllocFailSegT_facts hx).2.1 t ht).elim,
      fun cc t ht => ((bigAllocFailSegT_facts hx).2.2 cc t ht).elim⟩
  · exact ⟨(bigAccessSegT_facts hx).1, fun t ht => by
      have h := (bigAccessSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, bigOffAccess, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigAccessMem, bigAccessFail, List.length_cons,
        List.length_nil] <;> omega,
    fun cc t ht => by
      have h := (bigAccessSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, bigOffAccess, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigAccessMem, List.length_cons, List.length_nil] <;>
        omega⟩
  · exact ⟨(bigSwapSegT_facts hx).1, fun t ht => by
      have h := (bigSwapSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, bigOffSwap, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigSwapMem, bigSwapFail, List.length_cons,
        List.length_nil] <;> omega,
    fun cc t ht => by
      have h := (bigSwapSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, bigOffSwap, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigSwapMem, List.length_cons, List.length_nil] <;>
        omega⟩
  · exact ⟨(bigAllocFreeSegT_facts hx).1, fun t ht => by
      have h := (bigAllocFreeSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, bigOffAllocFree2, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, List.length_nil] <;> omega,
    fun cc t ht => by
      have h := (bigAllocFreeSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, bigOffAllocFree2, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, List.length_nil] <;> omega⟩
  · exact ⟨(bigQuarantineSegT_facts hx).1, fun t ht => by
      have h := (bigQuarantineSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, bigOffQuarantine, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigPairStore, bigPairFail, List.length_cons,
        List.length_nil] <;> omega,
    fun cc t ht => by
      have h := (bigQuarantineSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, bigOffQuarantine, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigPairStore, List.length_cons, List.length_nil] <;>
        omega⟩
  · exact ⟨(bigEraseSegT_facts hx).1, fun t ht => by
      have h := (bigEraseSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, bigOffErase, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigPairStore, bigPairFail, List.length_cons,
        List.length_nil] <;> omega,
    fun cc t ht => by
      have h := (bigEraseSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, bigOffErase, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigPairStore, List.length_cons, List.length_nil] <;>
        omega⟩
  · exact ⟨(bigPersistSegT_facts hx).1, fun t ht => by
      have h := (bigPersistSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, bigOffPersist, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigPairFail, List.length_cons, List.length_nil] <;>
        omega,
    fun cc t ht => by
      have h := (bigPersistSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, bigOffPersist, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] <;> omega⟩
  · exact ⟨(bigProtectSegT_facts hx).1, fun t ht => by
      have h := (bigProtectSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, bigOffProtect, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigPairStore, bigPairFail, List.length_cons,
        List.length_nil] <;> omega,
    fun cc t ht => by
      have h := (bigProtectSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, bigOffProtect, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigPairStore, List.length_cons, List.length_nil] <;>
        omega⟩
  · exact ⟨(bigRevokeSegT_facts hx).1, fun t ht => by
      have h := (bigRevokeSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, bigOffRevoke, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigPairStore, bigPairFail, List.length_cons,
        List.length_nil] <;> omega,
    fun cc t ht => by
      have h := (bigRevokeSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, bigOffRevoke, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigPairStore, List.length_cons, List.length_nil] <;>
        omega⟩
  · exact ⟨(bigGrantSegT_facts hx).1, fun t ht => by
      have h := (bigGrantSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, bigOffGrant, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] <;> omega,
    fun cc t ht => by
      have h := (bigGrantSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, bigOffGrant, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] <;> omega⟩
  · exact ⟨(bigShareSegT_facts hx).1, fun t ht => by
      have h := (bigShareSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, bigOffShare, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] <;> omega,
    fun cc t ht => by
      have h := (bigShareSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, bigOffShare, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] <;> omega⟩
  · exact ⟨(bigCtEqSegT_facts hx).1, fun t ht => by
      have h := (bigCtEqSegT_facts hx).2.1 t ht
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [bigJumpTargets, bigOffCtEq, List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false] <;> omega,
    fun cc t ht => by
      have h := (bigCtEqSegT_facts hx).2.2 cc t ht
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [bigJumpTargets, bigOffCtEq, List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false] <;> omega⟩
  · exact ⟨(bigReleasedSegT_facts hx).1,
      fun t ht => ((bigReleasedSegT_facts hx).2.1 t ht).elim,
      fun cc t ht => ((bigReleasedSegT_facts hx).2.2 cc t ht).elim⟩
  · exact ⟨(bigHashSegT_facts hx).1, fun t ht => ((bigHashSegT_facts hx).2.1 t ht).elim,
      fun cc t ht => ((bigHashSegT_facts hx).2.2 cc t ht).elim⟩
  · exact ⟨(bigMacSegT_facts hx).1, fun t ht => by
      have h := (bigMacSegT_facts hx).2.1 t ht
      rw [h]
      simp only [bigJumpTargets, bigOffMac, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, bigMacMem, bigMacFail, List.length_cons,
        List.length_nil] <;> omega,
    fun cc t ht => by
      have h := (bigMacSegT_facts hx).2.2 cc t ht
      rw [h]
      simp only [bigJumpTargets, bigOffMac, List.mem_cons, List.mem_singleton,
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
