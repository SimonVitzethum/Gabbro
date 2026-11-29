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
  simp only [AcceleratorRow.gut, AcceleratorRow.beispiel,
    AccelRing.doorbellOffset, AccelRing.entryBytes,
    List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil,
    List.mem_cons, List.not_mem_nil, List.forall_mem_cons,
    reduceCtorEq, not_false_eq_true, false_or, true_or, or_false, false_imp_iff,
    imp_true_iff, Nat.reduceLT, Nat.reduceAdd, Nat.reduceSub,
    true_and, and_true]
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.cons_ne_nil]
  · intro r hr
    subst r
    omega
  · intro u hu
    rcases hu with rfl | rfl | rfl | rfl
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        reduceCtorEq, not_false_eq_true, List.cons_ne_nil, true_and, and_true]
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
