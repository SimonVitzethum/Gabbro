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
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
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
  rcases hx with rfl | rfl | rfl <;>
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

/-- Encodability and jump targets of an operation-pair segment (no trailing free), from the
    facts of its operation lists. -/
theorem opSegT_facts {off label kind purpose : Nat}
    {memOps failOps tailOps : List (S.SInstr × Option S.SOp)}
    (hmem : PairListFacts memOps) (hfail : PairListFacts failOps)
    (htail : PairListFacts tailOps) {x : S.SInstr × Option S.SOp}
    (hx : x ∈ opSegT off label kind purpose memOps failOps tailOps) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 16 + memOps.length + failOps.length) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 16 + memOps.length) := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  simp only [opSegT, List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false, or_assoc] at hx
  rcases hx with rfl | rfl | rfl | rfl | hxg | rfl | hxm | rfl | hxf | hxt
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨bigGuard_encodable hxg, fun t ht => ?_, fun cc t ht => ?_⟩
    · simp only [bigGuard, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hxg
      rcases hxg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (injection ht)
    · exact (bigGuard_jumps hxg).2 cc t ht
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · exact ⟨(hmem x hxm).1, fun t ht => ((hmem x hxm).2.1 t ht).elim,
      fun cc t ht => ((hmem x hxm).2.2 cc t ht).elim⟩
  · refine ⟨?_, fun t ht => ?_, fun cc t ht => by injection ht⟩
    · simp only [S.SInstr.encodable]
    · injection ht with ht'
      exact ht'.symm
  · exact ⟨(hfail x hxf).1, fun t ht => ((hfail x hxf).2.1 t ht).elim,
      fun cc t ht => ((hfail x hxf).2.2 cc t ht).elim⟩
  · exact ⟨(htail x hxt).1, fun t ht => ((htail x hxt).2.1 t ht).elim,
      fun cc t ht => ((htail x hxt).2.2 cc t ht).elim⟩

/-- Encodability and jump targets of a page segment, from the facts of its operation lists. -/
theorem pageSegT_facts {off label purpose : Nat}
    {memOps failOps tailOps : List (S.SInstr × Option S.SOp)}
    (hmem : PairListFacts memOps) (hfail : PairListFacts failOps)
    (htail : PairListFacts tailOps) {x : S.SInstr × Option S.SOp}
    (hx : x ∈ pageSegT off label purpose memOps failOps tailOps) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 16 + memOps.length + failOps.length) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 16 + memOps.length) := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  simp only [pageSegT, List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false, or_assoc] at hx
  rcases hx with rfl | rfl | rfl | rfl | hxg | rfl | hxm | rfl | hxf | hxt
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨bigGuard_encodable hxg, fun t ht => ?_, fun cc t ht => ?_⟩
    · simp only [bigGuard, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hxg
      rcases hxg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (injection ht)
    · exact (bigGuard_jumps hxg).2 cc t ht
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · exact ⟨(hmem x hxm).1, fun t ht => ((hmem x hxm).2.1 t ht).elim,
      fun cc t ht => ((hmem x hxm).2.2 cc t ht).elim⟩
  · refine ⟨?_, fun t ht => ?_, fun cc t ht => by injection ht⟩
    · simp only [S.SInstr.encodable]
    · injection ht with ht'
      exact ht'.symm
  · exact ⟨(hfail x hxf).1, fun t ht => ((hfail x hxf).2.1 t ht).elim,
      fun cc t ht => ((hfail x hxf).2.2 cc t ht).elim⟩
  · exact ⟨(htail x hxt).1, fun t ht => ((htail x hxt).2.1 t ht).elim,
      fun cc t ht => ((htail x hxt).2.2 cc t ht).elim⟩

/-- Encodability and jump targets of one guarded allocation block. -/
theorem allocOneT_facts {off : Nat} {h : S.GReg} {kind purpose : Nat}
    {x : S.SInstr × Option S.SOp} (hx : x ∈ allocOneT off h kind purpose) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 17) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 16) := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  simp only [allocOneT, List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false, or_assoc] at hx
  rcases hx with rfl | rfl | rfl | rfl | hxg | rfl | rfl | rfl
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨bigGuard_encodable hxg, fun t ht => ?_, fun cc t ht => ?_⟩
    · simp only [bigGuard, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hxg
      rcases hxg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (injection ht)
    · exact (bigGuard_jumps hxg).2 cc t ht
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]
  · refine ⟨?_, fun t ht => ?_, fun cc t ht => by injection ht⟩
    · simp only [S.SInstr.encodable]
    · injection ht with ht'
      exact ht'.symm
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable]

/-- Facts of the `CryptoWrap` segment: the three guarded allocations (jumps to the block
    joins, guard jumps to the failure moves) and the five tail moves without jumps. -/
theorem bigCryptoWrapSegT_facts {off : Nat} {x : S.SInstr × Option S.SOp}
    (hx : x ∈ bigCryptoWrapSegT off) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 17 ∨ t = off + 34 ∨ t = off + 51) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 16 ∨ t = off + 33 ∨ t = off + 50) := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  simp only [bigCryptoWrapSegT, List.mem_append, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false, or_assoc] at hx
  rcases hx with hx1 | hx2 | hx3 | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(allocOneT_facts hx1).1, fun t ht => by
      have h := (allocOneT_facts hx1).2.1 t ht
      rw [h]
      omega, fun cc t ht => by
      have h := (allocOneT_facts hx1).2.2 cc t ht
      rw [h]
      omega⟩
  · exact ⟨(allocOneT_facts hx2).1, fun t ht => by
      have h := (allocOneT_facts hx2).2.1 t ht
      rw [h]
      omega, fun cc t ht => by
      have h := (allocOneT_facts hx2).2.2 cc t ht
      rw [h]
      omega⟩
  · exact ⟨(allocOneT_facts hx3).1, fun t ht => by
      have h := (allocOneT_facts hx3).2.1 t ht
      rw [h]
      omega, fun cc t ht => by
      have h := (allocOneT_facts hx3).2.2 cc t ht
      rw [h]
      omega⟩
  · exact ⟨by simp only [S.SInstr.encodable], fun t ht => by injection ht,
      fun cc t ht => by injection ht⟩
  · exact ⟨by simp only [S.SInstr.encodable], fun t ht => by injection ht,
      fun cc t ht => by injection ht⟩
  · exact ⟨by simp only [S.SInstr.encodable], fun t ht => by injection ht,
      fun cc t ht => by injection ht⟩
  · exact ⟨by simp only [S.SInstr.encodable], fun t ht => by injection ht,
      fun cc t ht => by injection ht⟩
  · exact ⟨by simp only [S.SInstr.encodable], fun t ht => by injection ht,
      fun cc t ht => by injection ht⟩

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
    rfl | rfl | rfl | rfl | rfl <;> first
    | (refine ⟨bigGuard_encodable hg1, fun t ht => ?_,
        fun cc t ht => Or.inl ((bigGuard_jumps hg1).2 cc t ht)⟩
       simp only [bigGuard, List.mem_cons, List.mem_singleton, List.not_mem_nil,
         or_false] at hg1
       rcases hg1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
         injection ht)
    | (refine ⟨bigGuard_encodable hg2, fun t ht => ?_,
        fun cc t ht => Or.inr (Or.inl ((bigGuard_jumps hg2).2 cc t ht))⟩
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
