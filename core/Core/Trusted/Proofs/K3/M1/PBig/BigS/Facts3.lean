module

public import Core.Trusted.Proofs.K3.M1.PBig.BigS.Facts2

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
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩ <;>
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega

/-- Facts of the `Released` segment: encodable, no jumps. -/
theorem bigReleasedSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigReleasedSegT off) :
    x.1.encodable = true ∧ (∀ t, x.1 ≠ S.SInstr.jmp t) ∧
    ∀ cc t, x.1 ≠ S.SInstr.jcc cc t := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  simp only [bigReleasedSegT, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩ <;>
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega

/-- Facts of the `Hash` segment: encodable, no jumps. -/
theorem bigHashSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigHashSegT off) :
    x.1.encodable = true ∧ (∀ t, x.1 ≠ S.SInstr.jmp t) ∧
    ∀ cc t, x.1 ≠ S.SInstr.jcc cc t := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  simp only [bigHashSegT, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;>
    refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩ <;>
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega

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
  rcases hx with rfl | rfl <;>
    refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩ <;>
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega

/-- Facts of the `Mark` segment: encodable, no jumps. -/
theorem bigMarkSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigMarkSegT off) :
    x.1.encodable = true ∧ (∀ t, x.1 ≠ S.SInstr.jmp t) ∧
    ∀ cc t, x.1 ≠ S.SInstr.jcc cc t := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  simp only [bigMarkSegT, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;>
    refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩ <;>
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega

/-- Facts of the `Assert` segment: encodable, no jumps. -/
theorem bigAssertSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigAssertSegT off) :
    x.1.encodable = true ∧ (∀ t, x.1 ≠ S.SInstr.jmp t) ∧
    ∀ cc t, x.1 ≠ S.SInstr.jcc cc t := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  simp only [bigAssertSegT, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;>
    refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩ <;>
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
    rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩ <;>
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega

/-- Facts of the `Auth` segment: encodable, no jumps. -/
theorem bigAuthSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigAuthSegT off) :
    x.1.encodable = true ∧ (∀ t, x.1 ≠ S.SInstr.jmp t) ∧
    ∀ cc t, x.1 ≠ S.SInstr.jcc cc t := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  simp only [bigAuthSegT, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩ <;>
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega

/-- Facts of the `Tail` segment: encodable, no jumps. -/
theorem bigTailSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigTailSegT off) :
    x.1.encodable = true ∧ (∀ t, x.1 ≠ S.SInstr.jmp t) ∧
    ∀ cc t, x.1 ≠ S.SInstr.jcc cc t := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  simp only [bigTailSegT, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;>
    refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩ <;>
    simp only [S.SInstr.encodable, decide_eq_true_eq] <;> omega

/-- Facts of the `CryptoWrap` segment: the three guarded allocations (no unconditional jumps,
    guard jumps to the exit at `off + 63` resp. the failure blocks at `off + 59` and
    `off + 54`), the success tail and failure blocks (unconditional jumps to the exit). -/
theorem bigCryptoWrapSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigCryptoWrapSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 63) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 63 ∨ t = off + 59 ∨ t = off + 54) := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  simp only [bigCryptoWrapSegT, List.mem_append, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false, or_assoc] at hx
  rcases hx with hx1 | hx2 | hx3 | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact ⟨(allocOneT_facts hx1).1, fun t ht => ((allocOneT_facts hx1).2.1 t ht).elim,
      fun cc t ht => Or.inl ((allocOneT_facts hx1).2.2 cc t ht)⟩
  · exact ⟨(allocOneT_facts hx2).1, fun t ht => ((allocOneT_facts hx2).2.1 t ht).elim,
      fun cc t ht => Or.inr (Or.inl ((allocOneT_facts hx2).2.2 cc t ht))⟩
  · exact ⟨(allocOneT_facts hx3).1, fun t ht => ((allocOneT_facts hx3).2.1 t ht).elim,
      fun cc t ht => Or.inr (Or.inr ((allocOneT_facts hx3).2.2 cc t ht))⟩
  · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq]; omega,
      fun t ht => by injection ht, fun cc t ht => by injection ht⟩
  · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq]; omega,
      fun t ht => by injection ht, fun cc t ht => by injection ht⟩
  · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq]; omega,
      fun t ht => by injection ht, fun cc t ht => by injection ht⟩
  · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq]; omega,
      fun t ht => by injection ht, fun cc t ht => by injection ht⟩
  · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq]; omega,
      fun t ht => by injection ht, fun cc t ht => by injection ht⟩
  · refine ⟨by simp only [S.SInstr.encodable], fun t ht => ?_,
      fun cc t ht => by injection ht⟩
    injection ht with ht'
    exact ht'.symm
  · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq]; omega,
      fun t ht => by injection ht, fun cc t ht => by injection ht⟩
  · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq]; omega,
      fun t ht => by injection ht, fun cc t ht => by injection ht⟩
  · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq]; omega,
      fun t ht => by injection ht, fun cc t ht => by injection ht⟩
  · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq]; omega,
      fun t ht => by injection ht, fun cc t ht => by injection ht⟩
  · refine ⟨by simp only [S.SInstr.encodable], fun t ht => ?_,
      fun cc t ht => by injection ht⟩
    injection ht with ht'
    exact ht'.symm
  · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq]; omega,
      fun t ht => by injection ht, fun cc t ht => by injection ht⟩
  · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq]; omega,
      fun t ht => by injection ht, fun cc t ht => by injection ht⟩
  · exact ⟨by simp only [S.SInstr.encodable, decide_eq_true_eq]; omega,
      fun t ht => by injection ht, fun cc t ht => by injection ht⟩
  · refine ⟨by simp only [S.SInstr.encodable], fun t ht => ?_,
      fun cc t ht => by injection ht⟩
    injection ht with ht'
    exact ht'.symm

/-- Facts of the `CtEq` segment: encodable; the unconditional jumps (the success tail's and the
    failure block's) target the exit at `off + 48`, and the conditional jumps are the two
    guards, to the exit resp. the failure block at `off + 44`. -/
theorem bigCtEqSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigCtEqSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 48) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 48 ∨ t = off + 44) := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  simp only [bigCtEqSegT, List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false, or_assoc] at hx
  rcases hx with rfl | rfl | rfl | rfl | hg1 | rfl | rfl | rfl | rfl | rfl | hg2 |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> first
    | (refine ⟨bigGuard_encodable hg1, fun t ht => ?_,
        fun cc t ht => Or.inl ((bigGuard_jumps hg1).2 cc t ht)⟩
       simp only [bigGuard, List.mem_cons, List.mem_singleton, List.not_mem_nil,
         or_false] at hg1
       rcases hg1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
         injection ht)
    | (refine ⟨bigGuard_encodable hg2, fun t ht => ?_,
        fun cc t ht => Or.inr ((bigGuard_jumps hg2).2 cc t ht)⟩
       simp only [bigGuard, List.mem_cons, List.mem_singleton, List.not_mem_nil,
         or_false] at hg2
       rcases hg2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
         injection ht)
    | (refine ⟨by simp only [S.SInstr.encodable], fun t ht => ?_,
        fun cc t ht => by injection ht⟩
       injection ht with ht'
       omega)
    | (refine ⟨?_, fun t ht => by injection ht, fun cc t ht => ?_⟩
       · simp only [S.SInstr.encodable]
       · injection ht with _ ht'
         omega)
    | (refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
       simp only [S.SInstr.encodable, S.Mem.encodable, decide_eq_true_eq] <;> omega)

end Gabbro.Core.Goal.M1
