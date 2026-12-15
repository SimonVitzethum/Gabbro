module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.ListsB33
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-- The events of context `1` in the erasure-ordered execution. -/
theorem heventsErase1 : xEraseB12.EventsOf 1 (idxFrom 13 [eraseEvB12, tickEvB11, touchEvB11]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hc := evsEraseB12_cases hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [allocEv16, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [spawnEvB11, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [storeEvB12, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · exact mem_idxFrom.mpr ⟨0, eraseEvB12, hi, rfl⟩
    · exact mem_idxFrom.mpr ⟨1, tickEvB11, hi, rfl⟩
    · exact mem_idxFrom.mpr ⟨2, touchEvB11, hi, rfl⟩
  · intro p hp
    obtain ⟨j, e, hj, rfl⟩ := mem_idxFrom.mp hp
    have hevm : e ∈ [eraseEvB12, tickEvB11, touchEvB11] := List.mem_of_getElem? hj
    refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
    · show ([tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN,
          spawnEvB11, tickEvN, touchEvN] ++ [storeEvB12, tickEvN, touchEvN] ++
        [eraseEvB12, tickEvB11, touchEvB11])[13 + j]? = some e
      have hbound : 13 ≤ 13 + j := by omega
      rw [List.getElem?_append_right hbound]
      simpa only [List.length_append, List.length_cons, List.length_nil,
        Nat.add_sub_cancel_left] using hj
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hevm
      rcases hevm with rfl | rfl | rfl <;> rfl
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hevm
      rcases hevm with rfl | rfl | rfl <;> rfl
  · apply List.Pairwise.cons
    · intro p hp
      obtain ⟨j, e, hj, rfl⟩ := mem_idxFrom.mp hp
      have hjlen : j < 2 := (List.getElem_of_getElem? hj).1
      interval_cases j
      · exact Hb.po ⟨by omega, eraseEvB12, tickEvB11, rfl, rfl, rfl, rfl, rfl⟩
      · exact Hb.po ⟨by omega, eraseEvB12, touchEvB11, rfl, rfl, rfl, rfl, rfl⟩
    · apply List.Pairwise.cons
      · intro p hp
        obtain ⟨j, e, hj, rfl⟩ := mem_idxFrom.mp hp
        have hjlen : j < 1 := (List.getElem_of_getElem? hj).1
        interval_cases j
        exact Hb.po ⟨by omega, tickEvB11, touchEvB11, rfl, rfl, rfl, rfl, rfl⟩
      · apply List.Pairwise.cons
        · intro p hp
          exact absurd hp List.not_mem_nil
        · exact List.Pairwise.nil

/-- The events of context `1` in the erasure-ordered execution. -/
theorem heventsErase1 : xEraseB12.EventsOf 1 (idxFrom 13 [eraseEvB12, tickEvB11, touchEvB11]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hc := evsEraseB12_cases hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [allocEv16, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [spawnEvB11, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [storeEvB12, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · exact mem_idxFrom.mpr ⟨0, eraseEvB12, hi, rfl⟩
    · exact mem_idxFrom.mpr ⟨1, tickEvB11, hi, rfl⟩
    · exact mem_idxFrom.mpr ⟨2, touchEvB11, hi, rfl⟩
  · intro p hp
    obtain ⟨j, e, hj, rfl⟩ := mem_idxFrom.mp hp
    have hevm : e ∈ [eraseEvB12, tickEvB11, touchEvB11] := List.mem_of_getElem? hj
    refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
    · show ([tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN,
          spawnEvB11, tickEvN, touchEvN] ++ [storeEvB12, tickEvN, touchEvN] ++
        [eraseEvB12, tickEvB11, touchEvB11])[13 + j]? = some e
      have hbound : 13 ≤ 13 + j := by omega
      rw [List.getElem?_append_right hbound]
      simpa only [List.length_append, List.length_cons, List.length_nil,
        Nat.add_sub_cancel_left] using hj
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hevm
      rcases hevm with rfl | rfl | rfl <;> rfl
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hevm
      rcases hevm with rfl | rfl | rfl <;> rfl
  · apply List.Pairwise.cons
    · intro p hp
      obtain ⟨j, e, hj, rfl⟩ := mem_idxFrom.mp hp
      have hjlen : j < 2 := (List.getElem_of_getElem? hj).1
      interval_cases j
      · exact Hb.po ⟨by omega, eraseEvB12, tickEvB11, rfl, rfl, rfl, rfl, rfl⟩
      · exact Hb.po ⟨by omega, eraseEvB12, touchEvB11, rfl, rfl, rfl, rfl, rfl⟩
    · apply List.Pairwise.cons
      · intro p hp
        obtain ⟨j, e, hj, rfl⟩ := mem_idxFrom.mp hp
        have hjlen : j < 1 := (List.getElem_of_getElem? hj).1
        interval_cases j
        exact Hb.po ⟨by omega, tickEvB11, touchEvB11, rfl, rfl, rfl, rfl, rfl⟩
      · apply List.Pairwise.cons
        · intro p hp
          exact absurd hp List.not_mem_nil
        · exact List.Pairwise.nil

end Gabbro.Core.Goal.M1.RefAB3
