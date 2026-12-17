module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB27
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-- The events of context `1` in `xCrashB11`: the crash and its free
    segment. -/
theorem heventsCrash1 : xCrashB11.EventsOf 1
    ([(12, Ev.crash)] ++ (idxFrom 25 [freeEvB11, tickEvB11, touchEvB11])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hc := evsCrashB11_cases hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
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
    · exact List.mem_append_left _ List.mem_cons_self
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) hctx)
      · simp only [allocEvB11, reduceCtorEq] at hcrash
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
    · exact List.mem_append_right _ (mem_idxFrom.mpr ⟨0, freeEvB11, hi, rfl⟩)
    · exact List.mem_append_right _ (mem_idxFrom.mpr ⟨1, tickEvB11, hi, rfl⟩)
    · exact List.mem_append_right _ (mem_idxFrom.mpr ⟨2, touchEvB11, hi, rfl⟩)
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · have hpeq : p = (12, Ev.crash) := List.mem_singleton.mp hp
      subst hpeq
      exact ⟨rfl, Or.inr rfl⟩
    · obtain ⟨j, e, hj, rfl⟩ := mem_idxFrom.mp hp
      have hevm : e ∈ [freeEvB11, tickEvB11, touchEvB11] := List.mem_of_getElem? hj
      refine ⟨?_, Or.inl ⟨?_, ?_⟩⟩
      · show ([tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
            spawnEvB11, tickEvN, touchEvN] ++ [Ev.crash] ++
          [tickEvN, touchEvN, allocEvB11, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
            spawnEvB11, tickEvN, touchEvN] ++ [freeEvB11, tickEvB11, touchEvB11])[25 + j]?
          = some e
        have hbound : 25 ≤ 25 + j := by omega
        rw [List.getElem?_append_right hbound]
        simpa only [List.length_append, List.length_cons, List.length_nil,
          Nat.add_sub_cancel_left] using hj
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hevm
        rcases hevm with rfl | rfl | rfl <;> rfl
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hevm
        rcases hevm with rfl | rfl | rfl <;> rfl
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · apply List.Pairwise.cons
      · intro p hp
        exact absurd hp List.not_mem_nil
      · exact List.Pairwise.nil
    · apply List.Pairwise.cons
      · intro p hp
        obtain ⟨j, e, hj, rfl⟩ := mem_idxFrom.mp hp
        have hjlen : j < 2 := (List.getElem_of_getElem? hj).1
        interval_cases j
        · exact Hb.po ⟨by omega, freeEvB11, tickEvB11, rfl, rfl, rfl, rfl, rfl⟩
        · exact Hb.po ⟨by omega, freeEvB11, touchEvB11, rfl, rfl, rfl, rfl, rfl⟩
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
    · intro p hp q hq
      have hpeq : p = (12, Ev.crash) := List.mem_singleton.mp hp
      subst hpeq
      obtain ⟨j, e, hj, rfl⟩ := mem_idxFrom.mp hq
      have hevq : evsCrashB11[25 + j]? = some e := by
        have hbound : 25 ≤ 25 + j := by omega
        show ([tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
            spawnEvB11, tickEvN, touchEvN] ++ [Ev.crash] ++
          [tickEvN, touchEvN, allocEvB11, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
            spawnEvB11, tickEvN, touchEvN] ++ [freeEvB11, tickEvB11, touchEvB11])[25 + j]?
          = some e
        rw [List.getElem?_append_right hbound]
        simpa only [List.length_append, List.length_cons, List.length_nil,
          Nat.add_sub_cancel_left] using hj
      exact ofList_wellFormed_any.crashOut 12 (25 + j) rfl ⟨e, hevq⟩ (by omega)

/-- The events of any other context in `xCrashB11`: only the crash. -/
theorem heventsCrashOther {c : Nat} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    xCrashB11.EventsOf c [(12, Ev.crash)] := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hc := evsCrashB11_cases hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [allocEv16, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [allocEv16, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [spawnEvB11, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [spawnEvB11, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · exact List.mem_cons_self
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [allocEvB11, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [allocEvB11, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [spawnEvB11, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [spawnEvB11, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [tickEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvN, Ev.ctx] at hctx
        exact absurd hctx.symm hc0
      · simp only [touchEvN, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [freeEvB11, Ev.ctx] at hctx
        exact absurd hctx.symm hc1
      · simp only [freeEvB11, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [tickEvB11, Ev.ctx] at hctx
        exact absurd hctx.symm hc1
      · simp only [tickEvB11, reduceCtorEq] at hcrash
    · rcases hdisj with ⟨hctx, -⟩ | hcrash
      · simp only [touchEvB11, Ev.ctx] at hctx
        exact absurd hctx.symm hc1
      · simp only [touchEvB11, reduceCtorEq] at hcrash
  · intro p hp
    have hpeq : p = (12, Ev.crash) := List.mem_singleton.mp hp
    subst hpeq
    exact ⟨rfl, Or.inr rfl⟩
  · apply List.Pairwise.cons
    · intro p hp
      exact absurd hp List.not_mem_nil
    · exact List.Pairwise.nil

end Gabbro.Core.Goal.M1.RefAB3
