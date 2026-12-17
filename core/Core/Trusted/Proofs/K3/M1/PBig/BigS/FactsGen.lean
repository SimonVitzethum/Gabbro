module

public import Core.Trusted.Proofs.K3.M1.PBig.BigS.FactsB

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Generic pair-segment facts for `bigTemplate` (assignment K3-W4): the operation-list facts
  and their assembly for the pair, operation-pair, page and single-allocation builders.
-/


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
  · exact ⟨fun t ht => by injection ht, fun cc t ht => by injection ht⟩
  · exact ⟨fun t ht => by injection ht, fun cc t ht => by injection ht⟩
  · exact ⟨fun t ht => by injection ht, fun cc t ht => by injection ht⟩
  · refine ⟨fun t ht => by injection ht, fun cc t ht => ?_⟩
    injection ht with _ ht'
    exact ht'.symm
  · exact ⟨fun t ht => by injection ht, fun cc t ht => by injection ht⟩
  · exact ⟨fun t ht => by injection ht, fun cc t ht => by injection ht⟩
  · refine ⟨fun t ht => by injection ht, fun cc t ht => ?_⟩
    injection ht with _ ht'
    exact ht'.symm
  · exact ⟨fun t ht => by injection ht, fun cc t ht => by injection ht⟩
  · exact ⟨fun t ht => by injection ht, fun cc t ht => by injection ht⟩
  · refine ⟨fun t ht => by injection ht, fun cc t ht => ?_⟩
    injection ht with _ ht'
    exact ht'.symm
/-- The facts supplied for each operation list of a pair segment. -/
def PairListFacts (l : List (S.SInstr × Option S.SOp)) : Prop :=
  ∀ y ∈ l, y.1.encodable = true ∧ (∀ t, y.1 ≠ S.SInstr.jmp t) ∧
    ∀ cc t, y.1 ≠ S.SInstr.jcc cc t

/-- Encodability and jump targets of a pair segment, from the facts of its operation lists: the
    only unconditional jump is the segment's own (over the failure block, to the exit), the only
    conditional jumps are the guard's (to the failure block). -/
theorem pairSegT_facts {off label kind purpose : Nat}
    {memOps tailOps : List (S.SInstr × Option S.SOp)}
    (hmem : PairListFacts memOps)
    (htail : PairListFacts tailOps) {x : S.SInstr × Option S.SOp}
    (hx : x ∈ pairSegT off label kind purpose memOps tailOps) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 20 + memOps.length + tailOps.length) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 18 + memOps.length + tailOps.length) := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  simp only [pairSegT, List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false, or_assoc] at hx
  rcases hx with rfl | rfl | rfl | rfl | hxg | rfl | rfl | hxm | hxt | rfl | rfl | rfl | rfl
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
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega
  · exact ⟨(hmem x hxm).1, fun t ht => ((hmem x hxm).2.1 t ht).elim,
      fun cc t ht => ((hmem x hxm).2.2 cc t ht).elim⟩
  · exact ⟨(htail x hxt).1, fun t ht => ((htail x hxt).2.1 t ht).elim,
      fun cc t ht => ((htail x hxt).2.2 cc t ht).elim⟩
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega
  · refine ⟨?_, fun t ht => ?_, fun cc t ht => by injection ht⟩
    · simp only [S.SInstr.encodable]
    · injection ht with ht'
      exact ht'.symm
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega


/-- Encodability and jump targets of an operation-pair segment (no trailing free), from the
    facts of its operation lists. -/
theorem opSegT_facts {off label kind purpose : Nat}
    {memOps tailOps : List (S.SInstr × Option S.SOp)}
    (hmem : PairListFacts memOps)
    (htail : PairListFacts tailOps) {x : S.SInstr × Option S.SOp}
    (hx : x ∈ opSegT off label kind purpose memOps tailOps) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 19 + memOps.length + tailOps.length) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 17 + memOps.length + tailOps.length) := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  simp only [opSegT, List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false, or_assoc] at hx
  rcases hx with rfl | rfl | rfl | rfl | hxg | rfl | rfl | hxm | hxt | rfl | rfl | rfl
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
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega
  · exact ⟨(hmem x hxm).1, fun t ht => ((hmem x hxm).2.1 t ht).elim,
      fun cc t ht => ((hmem x hxm).2.2 cc t ht).elim⟩
  · exact ⟨(htail x hxt).1, fun t ht => ((htail x hxt).2.1 t ht).elim,
      fun cc t ht => ((htail x hxt).2.2 cc t ht).elim⟩
  · refine ⟨?_, fun t ht => ?_, fun cc t ht => by injection ht⟩
    · simp only [S.SInstr.encodable]
    · injection ht with ht'
      exact ht'.symm
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega

/-- Encodability and jump targets of a page segment, from the facts of its operation lists. -/
theorem pageSegT_facts {off label purpose : Nat}
    {memOps tailOps : List (S.SInstr × Option S.SOp)}
    (hmem : PairListFacts memOps)
    (htail : PairListFacts tailOps) {x : S.SInstr × Option S.SOp}
    (hx : x ∈ pageSegT off label purpose memOps tailOps) :
    x.1.encodable = true ∧
    (∀ t, x.1 = S.SInstr.jmp t → t = off + 19 + memOps.length + tailOps.length) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = off + 17 + memOps.length + tailOps.length) := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  simp only [pageSegT, List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false, or_assoc] at hx
  rcases hx with rfl | rfl | rfl | rfl | hxg | rfl | rfl | hxm | hxt | rfl | rfl | rfl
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
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega
  · exact ⟨(hmem x hxm).1, fun t ht => ((hmem x hxm).2.1 t ht).elim,
      fun cc t ht => ((hmem x hxm).2.2 cc t ht).elim⟩
  · exact ⟨(htail x hxt).1, fun t ht => ((htail x hxt).2.1 t ht).elim,
      fun cc t ht => ((htail x hxt).2.2 cc t ht).elim⟩
  · refine ⟨?_, fun t ht => ?_, fun cc t ht => by injection ht⟩
    · simp only [S.SInstr.encodable]
    · injection ht with ht'
      exact ht'.symm
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega

/-- Encodability and jump targets of one guarded allocation block: no unconditional jump, and
    the guard's conditional jumps target the failure block `err`. -/
theorem allocOneT_facts {off err : Nat} {h : S.GReg} {kind purpose : Nat}
    {x : S.SInstr × Option S.SOp} (hx : x ∈ allocOneT off err h kind purpose) :
    x.1.encodable = true ∧
    (∀ t, x.1 ≠ S.SInstr.jmp t) ∧
    (∀ cc t, x.1 = S.SInstr.jcc cc t → t = err) := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  simp only [allocOneT, List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false, or_assoc] at hx
  rcases hx with rfl | rfl | rfl | rfl | hxg | rfl | rfl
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
  · refine ⟨?_, fun t ht => by injection ht, fun cc t ht => by injection ht⟩
    simp only [S.SInstr.encodable, decide_eq_true_eq]
    omega


end Gabbro.Core.Goal.M1
