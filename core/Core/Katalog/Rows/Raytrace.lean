module

public import Core.Katalog.Rows.Form

@[expose] public section

namespace Gabbro.Core.Katalog

/-- A ray tracing family of one vendor. The name selects the family; the
    structural fields keep the same shape as `AcceleratorRow.m2Gpu` and promise
    nothing beyond it. Only what the row grants through `capability` matters to
    the checker: the trusted translation, the memory classes and the ray units. -/
def AcceleratorRow.amdRay : AcceleratorRow :=
  { space := { mmu := true, pageFormat := 7, mapRights := [.read, .readWrite] }
    rings := [⟨0x1000, 32⟩]
    dispatchLayout := 2
    completion := { timeoutCycles := 100000, onTimeout := .hung }
    recovery := { reset := true, quarantine := true }
    memories := [.global, .shared, .perLane]
    units := [.mma [.f16, .bf16, .tf32], .rayIntersect, .rayTraverse, .textureSample] }

/-- The Intel ray tracing unit (RTU) as its own catalogue row: same structural
    shape, selected by its own name. -/
def AcceleratorRow.intelRtu : AcceleratorRow :=
  { space := { mmu := true, pageFormat := 7, mapRights := [.read, .readWrite] }
    rings := [⟨0x1000, 32⟩]
    dispatchLayout := 2
    completion := { timeoutCycles := 100000, onTimeout := .hung }
    recovery := { reset := true, quarantine := true }
    memories := [.global, .shared, .perLane]
    units := [.mma [.f16, .bf16, .tf32], .rayIntersect, .rayTraverse, .textureSample] }

/- NVIDIA RT-Cores have no `AcceleratorRow` here: they are reached only
    through the vendor component as an environment row. The checker refuses the
    NVIDIA family as an accelerator selection (see `familyAdmissible`); a target
    without any ray unit runs the same cells as ordinary vector code. -/

/-- The AMD row is well formed: positive sizes and limits, distinct names, and
    a non-empty format list for the matrix unit. -/
theorem amdRay_wellFormed : AcceleratorRow.amdRay.gut := by
  unfold AcceleratorRow.gut AcceleratorRow.amdRay
  repeat' apply And.intro
  · rfl
  · simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      reduceCtorEq, false_or, not_false_eq_true, true_and, and_true]
  · exact List.cons_ne_nil _ _
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    simp only [AccelRing.entryBytes, Nat.reduceLT, Nat.reduceAdd]
  · simp only [AccelRing.doorbellOffset, List.map_cons, List.map_nil,
      List.nodup_cons, List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true]
  · simp only [AccelCompletion.timeoutCycles, Nat.reduceLT]
  · rfl
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
      List.nodup_nil, reduceCtorEq, false_or, not_false_eq_true, true_and, and_true]
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
      List.nodup_nil, reduceCtorEq, false_or, not_false_eq_true, true_and, and_true]
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · refine ⟨?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
          List.nodup_nil, reduceCtorEq, false_or, not_false_eq_true, true_and]
      · intro h
        cases h
    · trivial
    · trivial
    · trivial

/-- The Intel row is well formed, by the same structural argument. -/
theorem intelRtu_wellFormed : AcceleratorRow.intelRtu.gut := by
  unfold AcceleratorRow.gut AcceleratorRow.intelRtu
  repeat' apply And.intro
  · rfl
  · simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      reduceCtorEq, false_or, not_false_eq_true, true_and, and_true]
  · exact List.cons_ne_nil _ _
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    simp only [AccelRing.entryBytes, Nat.reduceLT, Nat.reduceAdd]
  · simp only [AccelRing.doorbellOffset, List.map_cons, List.map_nil,
      List.nodup_cons, List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true]
  · simp only [AccelCompletion.timeoutCycles, Nat.reduceLT]
  · rfl
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
      List.nodup_nil, reduceCtorEq, false_or, not_false_eq_true, true_and, and_true]
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
      List.nodup_nil, reduceCtorEq, false_or, not_false_eq_true, true_and, and_true]
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · refine ⟨?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
          List.nodup_nil, reduceCtorEq, false_or, not_false_eq_true, true_and]
      · intro h
        cases h
    · trivial
    · trivial
    · trivial

/-- Both ray rows grant the ray units the raytracing checker needs. -/
def RaytraceRowsGrantRayAussage : Prop :=
  AcceleratorRow.amdRay.capability (.unit .rayIntersect) ∧
  AcceleratorRow.amdRay.capability (.unit .rayTraverse) ∧
  AcceleratorRow.intelRtu.capability (.unit .rayIntersect) ∧
  AcceleratorRow.intelRtu.capability (.unit .rayTraverse)

theorem raytraceRows_grantRay : RaytraceRowsGrantRayAussage := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [AcceleratorRow.capability, AcceleratorRow.amdRay]
    exact List.mem_cons_of_mem _ (List.mem_cons_self _)
  · simp only [AcceleratorRow.capability, AcceleratorRow.amdRay]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _))
  · simp only [AcceleratorRow.capability, AcceleratorRow.intelRtu]
    exact List.mem_cons_of_mem _ (List.mem_cons_self _)
  · simp only [AcceleratorRow.capability, AcceleratorRow.intelRtu]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _))

end Gabbro.Core.Katalog
