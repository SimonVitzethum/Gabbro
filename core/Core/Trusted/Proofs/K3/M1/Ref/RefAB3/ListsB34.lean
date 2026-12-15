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

/-- Happens-before key lemma for the erasure-ordered execution: a
    context-`0` event at or after the spawn that happens-before a
    context-`1` event is the spawn itself. -/
theorem eraseB12_not_hb {a b : Nat} (hHb : Hb xEraseB12 a b)
    (ha : a ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]) (hb : b ∈ [13, 14, 15])
    (hge : 7 ≤ a) : a = 7 := by
  induction hHb with
  | @po ii jj hpo =>
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;>
      rcases hb with rfl | rfl | rfl <;>
      (have hctx := ofList_wellFormed_any.poSameCtx _ _ _ _ hpo rfl rfl;
        exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx))
  | @sw ii jj hsw =>
    rcases hsw with hacc | hhandoff | hspawn | hend | hpreempt
    · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, ha1, hb1, -, -, -, hrf, -, -⟩ := hacc
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;>
        simp only [show xEraseB12.event 13 = some eraseEvB12 from rfl,
          show xEraseB12.event 14 = some tickEvB11 from rfl,
          show xEraseB12.event 15 = some touchEvB11 from rfl, eraseEvB12, tickEvB11,
          touchEvB11, Option.some.injEq, reduceCtorEq] at hb1
    · have hshape := ofList_wellFormed_any.handoffShape _ _ hhandoff
      rcases hshape with ⟨c, c', l, r, haev, hbv⟩ | ⟨c, c', p, haev, hbv⟩ |
        ⟨c, d, hh, aa, e, haev, hbv, -⟩ | ⟨⟨e, haev⟩, hbv⟩ |
        ⟨c, d, hh, e, haev, hbv, -⟩ | ⟨⟨c, hh, d, haev⟩, hbv⟩ |
        ⟨c, q, m, haev, hbv, -⟩ | ⟨haev, hbv⟩ | ⟨c, c', l, haev, hbv⟩
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;>
          simp only [show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 0 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 1 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 2 = some allocEv16 from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 3 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 4 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 5 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 6 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 7 = some spawnEvB11 from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 8 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 9 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 10 = some storeEvB12 from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 11 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 12 =
                some touchEvN from rfl, tickEvN, touchEvN, allocEv16,
            spawnEvB11, storeEvB12, Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at haev
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;>
          simp only [show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 0 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 1 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 2 = some allocEv16 from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 3 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 4 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 5 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 6 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 7 = some spawnEvB11 from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 8 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 9 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 10 = some storeEvB12 from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 11 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 12 =
                some touchEvN from rfl, tickEvN, touchEvN, allocEv16,
            spawnEvB11, storeEvB12, Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at haev
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;>
          simp only [show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 0 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 1 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 2 = some allocEv16 from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 3 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 4 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 5 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 6 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 7 = some spawnEvB11 from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 8 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 9 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 10 = some storeEvB12 from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 11 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 12 =
                some touchEvN from rfl, tickEvN, touchEvN, allocEv16,
            spawnEvB11, storeEvB12, Ev.grant, Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at haev
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl <;>
          simp only [show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 13 = some eraseEvB12 from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 14 = some tickEvB11 from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 15 =
                some touchEvB11 from rfl, eraseEvB12, tickEvB11,
            touchEvB11, Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at hbv
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;>
          simp only [xEraseB12, Execution.ofList, evsEraseB12, List.getElem?_cons_succ,
            List.getElem?_cons_zero, tickEvN, touchEvN, allocEv16, spawnEvB11, storeEvB12,
            Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at haev
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;>
          simp only [show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 0 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 1 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 2 = some allocEv16 from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 3 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 4 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 5 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 6 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 7 = some spawnEvB11 from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 8 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 9 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 10 = some storeEvB12 from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 11 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 12 =
                some touchEvN from rfl, tickEvN, touchEvN, allocEv16,
            spawnEvB11, storeEvB12, Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at haev
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;>
          simp only [show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 0 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 1 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 2 = some allocEv16 from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 3 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 4 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 5 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 6 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 7 = some spawnEvB11 from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 8 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 9 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 10 = some storeEvB12 from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 11 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 12 =
                some touchEvN from rfl, tickEvN, touchEvN, allocEv16,
            spawnEvB11, storeEvB12, Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at haev
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;>
          simp only [show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 0 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 1 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 2 = some allocEv16 from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 3 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 4 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 5 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 6 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 7 = some spawnEvB11 from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 8 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 9 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 10 = some storeEvB12 from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 11 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 12 =
                some touchEvN from rfl, tickEvN, touchEvN, allocEv16,
            spawnEvB11, storeEvB12, Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at haev
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl <;>
          simp only [show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 0 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 1 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 2 = some allocEv16 from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 3 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 4 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 5 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 6 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 7 = some spawnEvB11 from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 8 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 9 = some touchEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 10 = some storeEvB12 from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 11 = some tickEvN from rfl,
            show (Execution.ofList evsEraseB12 (fun _ => 0) none).event 12 =
                some touchEvN from rfl, tickEvN, touchEvN, allocEv16,
            spawnEvB11, storeEvB12, Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at haev
    · obtain ⟨c, c', d, e, -, haev, -, -, -⟩ := hspawn
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;>
        first
          | rfl
          | simp only [show xEraseB12.event 0 = some tickEvN from rfl,
              show xEraseB12.event 1 = some touchEvN from rfl,
              show xEraseB12.event 2 = some allocEv16 from rfl,
              show xEraseB12.event 3 = some tickEvN from rfl,
              show xEraseB12.event 4 = some touchEvN from rfl,
              show xEraseB12.event 5 = some tickEvN from rfl,
              show xEraseB12.event 6 = some touchEvN from rfl,
              show xEraseB12.event 8 = some tickEvN from rfl,
              show xEraseB12.event 9 = some touchEvN from rfl,
              show xEraseB12.event 10 = some storeEvB12 from rfl,
              show xEraseB12.event 11 = some tickEvN from rfl,
              show xEraseB12.event 12 = some touchEvN from rfl, tickEvN, touchEvN, allocEv16,
              storeEvB12, spawnEvB11, Ev.spawn.injEq, Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at haev
    · obtain ⟨c, c', haev, -⟩ := hend
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;>
        simp only [show xEraseB12.event 0 = some tickEvN from rfl,
          show xEraseB12.event 1 = some touchEvN from rfl,
          show xEraseB12.event 2 = some allocEv16 from rfl,
          show xEraseB12.event 3 = some tickEvN from rfl,
          show xEraseB12.event 4 = some touchEvN from rfl,
          show xEraseB12.event 5 = some tickEvN from rfl,
          show xEraseB12.event 6 = some touchEvN from rfl,
          show xEraseB12.event 7 = some spawnEvB11 from rfl,
          show xEraseB12.event 8 = some tickEvN from rfl,
          show xEraseB12.event 9 = some touchEvN from rfl,
          show xEraseB12.event 10 = some storeEvB12 from rfl,
          show xEraseB12.event 11 = some tickEvN from rfl,
          show xEraseB12.event 12 = some touchEvN from rfl, tickEvN, touchEvN, allocEv16,
          spawnEvB11, storeEvB12, Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at haev
    · rcases hpreempt with ⟨c, c', hs, e, hbv, -, -⟩ | ⟨c, c', hs, c'', haev, -⟩
      · have hb13 := hb
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb13
        rcases hb13 with hb13 | hb13 | hb13
        · rename_i hbv
          rw [hb13] at hbv
          simp only [show xEraseB12.event 13 = some eraseEvB12 from rfl, eraseEvB12,
            Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at hbv
        · rename_i hbv
          rw [hb13] at hbv
          simp only [show xEraseB12.event 14 = some tickEvB11 from rfl, tickEvB11,
            Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at hbv
        · rename_i hbv
          rw [hb13] at hbv
          simp only [show xEraseB12.event 15 = some touchEvB11 from rfl, touchEvB11,
            Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at hbv
      · have ha13 := ha
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha13
        rcases ha13 with ha13 | ha13 | ha13 | ha13 | ha13 | ha13 | ha13 | ha13 | ha13 | ha13 |
          ha13 | ha13 | ha13
        · rename_i haev
          rw [ha13] at haev
          simp only [show xEraseB12.event 0 = some tickEvN from rfl, tickEvN,
            Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at haev
        · rename_i haev
          rw [ha13] at haev
          simp only [show xEraseB12.event 1 = some touchEvN from rfl, touchEvN,
            Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at haev
        · rename_i haev
          rw [ha13] at haev
          simp only [show xEraseB12.event 2 = some allocEv16 from rfl, allocEv16,
            Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at haev
        · rename_i haev
          rw [ha13] at haev
          simp only [show xEraseB12.event 3 = some tickEvN from rfl, tickEvN,
            Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at haev
        · rename_i haev
          rw [ha13] at haev
          simp only [show xEraseB12.event 4 = some touchEvN from rfl, touchEvN,
            Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at haev
        · rename_i haev
          rw [ha13] at haev
          simp only [show xEraseB12.event 5 = some tickEvN from rfl, tickEvN,
            Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at haev
        · rename_i haev
          rw [ha13] at haev
          simp only [show xEraseB12.event 6 = some touchEvN from rfl, touchEvN,
            Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at haev
        · rename_i haev
          rw [ha13] at haev
          simp only [show xEraseB12.event 7 = some spawnEvB11 from rfl, spawnEvB11,
            Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at haev
        · rename_i haev
          rw [ha13] at haev
          simp only [show xEraseB12.event 8 = some tickEvN from rfl, tickEvN,
            Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at haev
        · rename_i haev
          rw [ha13] at haev
          simp only [show xEraseB12.event 9 = some touchEvN from rfl, touchEvN,
            Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at haev
        · rename_i haev
          rw [ha13] at haev
          simp only [show xEraseB12.event 10 = some storeEvB12 from rfl, storeEvB12,
            Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at haev
        · rename_i haev
          rw [ha13] at haev
          simp only [show xEraseB12.event 11 = some tickEvN from rfl, tickEvN,
            Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at haev
        · rename_i haev
          rw [ha13] at haev
          simp only [show xEraseB12.event 12 = some touchEvN from rfl, touchEvN,
            Option.some.injEq, reduceCtorEq, exists_false, and_false, or_false, false_or] at haev
  | @trans a b k h1 h2 ih1 ih2 =>
    by_cases hk1 : b ∈ [13, 14, 15]
    · exact ih1 ha hk1 hge
    · have hk13 : b < 13 := by
        have hlt := ofList_wellFormed_any.hbForward _ _ h2
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb hk1
        omega
      have hk0 : b ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by
        have hlt1 := ofList_wellFormed_any.hbForward _ _ h1
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
        omega
      have hk7 : 7 ≤ b := by
        have hlt1 := ofList_wellFormed_any.hbForward _ _ h1
        omega
      have hkspawn : b = 7 := ih2 hk0 hb hk7
      subst hkspawn
      rcases Nat.lt_trichotomy a 7 with h | h | h
      · omega
      · exact h
      · exact absurd (ofList_wellFormed_any.hbForward a 7 h1) (by omega)

end Gabbro.Core.Goal.M1.RefAB3
