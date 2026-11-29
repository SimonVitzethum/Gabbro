module

public import Core.Katalog.Rows.Form

@[expose] public section

namespace Gabbro.Core.Katalog

/-- A concrete well-formed row: one ring, the three memory classes and a set of
    special units, with a fence that answers `hung` after its time limit. -/
def AcceleratorRow.beispiel : AcceleratorRow :=
  { space := { mmu := true, pageFormat := 0, mapRights := [.read, .readWrite] }
    rings := [⟨0, 16⟩]
    dispatchLayout := 1
    completion := { timeoutCycles := 100, onTimeout := .hung }
    recovery := { reset := true, quarantine := true }
    memories := [.global, .shared, .perLane]
    units := [.mma [.f16, .bf16], .rayIntersect, .rayTraverse, .textureSample] }

/-- Satisfiability: a concrete accelerator row meets every well-formedness
    condition. The row uses a positive layout identity, sizes and time limit. -/
theorem acceleratorRow_satisfiable : ∃ row : AcceleratorRow, row.gut := by
  refine ⟨AcceleratorRow.beispiel, ?_⟩
  unfold AcceleratorRow.gut
  repeat' apply And.intro
  · rfl
  · simp only [AcceleratorRow.beispiel, AccelAddressSpace.mapRights,
      List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      reduceCtorEq, false_or, not_false_eq_true, true_and, and_true]
  · exact List.cons_ne_nil _ _
  · intro r hr
    simp only [AcceleratorRow.beispiel, List.mem_singleton] at hr
    subst r
    simp only [AccelRing.entryBytes, Nat.reduceLT]
  · simp only [AcceleratorRow.beispiel, AccelRing.doorbellOffset,
      List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil,
      List.not_mem_nil, not_false_eq_true, and_true]
  · simp only [AcceleratorRow.beispiel, AccelCompletion.timeoutCycles, Nat.reduceLT]
  · rfl
  · simp only [AcceleratorRow.beispiel, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, List.nodup_nil, reduceCtorEq, false_or,
      not_false_eq_true, true_and, and_true]
  · simp only [AcceleratorRow.beispiel, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, List.nodup_nil, reduceCtorEq, false_or,
      not_false_eq_true, true_and, and_true]
  · intro u hu
    simp only [AcceleratorRow.beispiel, List.mem_cons, List.not_mem_nil,
      or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · refine ⟨?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          reduceCtorEq, false_or, not_false_eq_true, true_and]
      · intro h
        cases h
    · trivial
    · trivial
    · trivial

/-- Non-triviality: a row whose fence has no positive time limit is not well
    formed, so the conditions are not vacuous. -/
theorem acceleratorRow_nichtTrivial : ∃ row : AcceleratorRow, ¬ row.gut := by
  refine ⟨{ AcceleratorRow.beispiel with
    completion := { AcceleratorRow.beispiel.completion with timeoutCycles := 0 } }, ?_⟩
  intro h
  simp only [AcceleratorRow.gut, AcceleratorRow.beispiel,
    AccelRing.doorbellOffset, AccelRing.entryBytes,
    List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil,
    List.mem_cons, List.not_mem_nil, List.forall_mem_cons,
    reduceCtorEq, not_false_eq_true, false_or, true_or, or_false, false_imp_iff,
    imp_true_iff, Nat.reduceLT, Nat.reduceAdd, Nat.reduceSub,
    true_and, and_true, false_and, and_false] at h

end Gabbro.Core.Katalog
