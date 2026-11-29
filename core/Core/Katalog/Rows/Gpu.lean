module

public import Core.Katalog.Rows.Form

@[expose] public section

namespace Gabbro.Core.Katalog

/-- A concrete accelerator row for a GPU family. It names a trusted translation for the
    accelerator space, one submission ring, a positive fence limit and the three memory
    classes of a Gabbro kernel. Nothing outside the row is promised about the hardware. -/
def AcceleratorRow.m2Gpu : AcceleratorRow :=
  { space := { mmu := true, pageFormat := 7, mapRights := [.read, .readWrite] }
    rings := [⟨0x1000, 32⟩]
    dispatchLayout := 2
    completion := { timeoutCycles := 100000, onTimeout := .hung }
    recovery := { reset := true, quarantine := true }
    memories := [.global, .shared, .perLane]
    units := [.mma [.f16, .bf16, .tf32], .rayIntersect, .rayTraverse, .textureSample] }

/-- The GPU row is well formed: sizes, the fence limit and the format list are positive and
    the named identities are distinct. -/
theorem m2Gpu_wellFormed : AcceleratorRow.m2Gpu.gut := by
  unfold AcceleratorRow.gut AcceleratorRow.m2Gpu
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

end Gabbro.Core.Katalog
