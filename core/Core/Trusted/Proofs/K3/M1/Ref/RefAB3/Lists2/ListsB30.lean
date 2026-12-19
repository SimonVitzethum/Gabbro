module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB28
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  Event absence, allocation, domain and timing facts for the
  crash-scoped execution `xCrashB11`, factored out for the
  `CrashScoped` refutation.
-/

/-- Every event of the crash-scoped list is one of its nine distinct
    events. -/
theorem evsCrashB11_mem {i : Nat} {e : Ev} (h : evsCrashB11[i]? = some e) :
    e ∈ [tickEvN, touchEvN, allocEv16, spawnEvB11, Ev.crash, allocEvB11, freeEvB11,
      tickEvB11, touchEvB11] := by
  have hm := List.mem_of_getElem? h
  simp only [evsCrashB11, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      eq_self_iff_true, true_or, or_true, false_or]

/-- No access stands in the crash-scoped list. -/
theorem crashB11_no_access {i : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hi : evsCrashB11[i]? = some (.access hh e a d)) : False := by
  have hm := evsCrashB11_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, allocEvB11, spawnEvB11, freeEvB11, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No fault stands in the crash-scoped list. -/
theorem crashB11_no_fault {i l v : Nat}
    (hi : evsCrashB11[i]? = some (.fault l v)) : False := by
  have hm := evsCrashB11_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, allocEvB11, spawnEvB11, freeEvB11, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No noise stands in the crash-scoped list. -/
theorem crashB11_no_noise {i cell w : Nat}
    (hi : evsCrashB11[i]? = some (.noise cell w)) : False := by
  have hm := evsCrashB11_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, allocEvB11, spawnEvB11, freeEvB11, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No write-back stands in the crash-scoped list. -/
theorem crashB11_no_writeBack {i l : Nat}
    (hi : evsCrashB11[i]? = some (.writeBack l)) : False := by
  have hm := evsCrashB11_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, allocEvB11, spawnEvB11, freeEvB11, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No forced exit stands in the crash-scoped list. -/
theorem crashB11_no_preempt {i c c' : Nat} {hs : List Handle}
    (hi : evsCrashB11[i]? = some (.preempt c c' hs shp)) : False := by
  have hm := evsCrashB11_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, allocEvB11, spawnEvB11, freeEvB11, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No lock wait stands in the crash-scoped list. -/
theorem crashB11_no_lockWait {i c l : Nat}
    (hi : evsCrashB11[i]? = some (.lockWait c l)) : False := by
  have hm := evsCrashB11_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, allocEvB11, spawnEvB11, freeEvB11, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No join stands in the crash-scoped list. -/
theorem crashB11_no_join {i c c' : Nat}
    (hi : evsCrashB11[i]? = some (.join c c')) : False := by
  have hm := evsCrashB11_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, allocEvB11, spawnEvB11, freeEvB11, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No lock acquisition stands in the crash-scoped list. -/
theorem crashB11_no_lockAcquire {i c l r : Nat}
    (hi : evsCrashB11[i]? = some (.lockAcquire c l r)) : False := by
  have hm := evsCrashB11_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, allocEvB11, spawnEvB11, freeEvB11, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No reception stands in the crash-scoped list. -/
theorem crashB11_no_recv {i c : Nat} {m : Message}
    (hi : evsCrashB11[i]? = some (.recv c m)) : False := by
  have hm := evsCrashB11_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, allocEvB11, spawnEvB11, freeEvB11, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- No domain switch stands in the crash-scoped list. -/
theorem crashB11_no_switch {i c d : Nat} :
    evsCrashB11[i]? ≠ some (Ev.switchDomain c d shp) := by
  intro hi
  have hm := evsCrashB11_mem hi
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, tickEvN, touchEvN,
    allocEv16, allocEvB11, spawnEvB11, freeEvB11, tickEvB11, touchEvB11, reduceCtorEq] at hm

/-- The allocations of the crash-scoped list: index `2` generation
    `0` and index `13` generation `1`, both `512` words at base `0`. -/
theorem crashB11_allocEv {i c b s g o l p du shp : Nat} {kd : CellKind}
    {ly : Nat → Option (Nat × Nat)}
    (hi : evsCrashB11[i]? = some (.alloc c b s g o l kd p du ly shp)) :
    ((i = 2 ∧ g = 0) ∨ (i = 15 ∧ g = 1)) ∧ s = 512 ∧ b = 0 := by
  have hc := evsCrashB11_cases hi
  rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [allocEv16, Ev.alloc.injEq] at hcase
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcase
    exact ⟨Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [spawnEvB11, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [allocEvB11, Ev.alloc.injEq] at hcase
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hcase
    exact ⟨Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [spawnEvB11, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [freeEvB11, reduceCtorEq] at hcase
  · simp only [tickEvB11, reduceCtorEq] at hcase
  · simp only [touchEvB11, reduceCtorEq] at hcase

/-- The spawns of the crash-scoped list are at indices `7` and `18`,
    both of context `1` by context `0` into domain `0`. -/
theorem crashB11_spawn {i c₀ c d : Nat}
    (hi : evsCrashB11[i]? = some (.spawn c₀ c d)) :
    (i = 9 ∨ i = 22) ∧ c₀ = 0 ∧ c = 1 ∧ d = 0 := by
  have hc := evsCrashB11_cases hi
  rcases hc with ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨rfl, hcase⟩ | ⟨-, hcase⟩ |
    ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩ | ⟨-, hcase⟩
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [allocEv16, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [spawnEvB11, Ev.spawn.injEq] at hcase
    obtain ⟨rfl, rfl, rfl⟩ := hcase
    exact ⟨Or.inl rfl, rfl, rfl, rfl⟩
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [allocEvB11, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [spawnEvB11, Ev.spawn.injEq] at hcase
    obtain ⟨rfl, rfl, rfl⟩ := hcase
    exact ⟨Or.inr rfl, rfl, rfl, rfl⟩
  · simp only [tickEvN, reduceCtorEq] at hcase
  · simp only [touchEvN, reduceCtorEq] at hcase
  · simp only [freeEvB11, reduceCtorEq] at hcase
  · simp only [tickEvB11, reduceCtorEq] at hcase
  · simp only [touchEvB11, reduceCtorEq] at hcase

/-- Context `0` is in domain `0` throughout the crash-scoped
    execution. -/
theorem crashB11_dom (i : Nat) : xCrashB11.DomainAt 0 i 0 := by
  refine Or.inr ⟨fun s d' _ hs => (crashB11_no_switch hs).elim, Or.inr ⟨?_, rfl⟩⟩
  intro s c₀ d' hs
  exact False.elim ((by omega : ¬ ((0 : Nat) = 1)) (crashB11_spawn hs).2.2.1)

/-- Context `1` is in domain `0` at its free in the crash-scoped
    execution, by the second spawn. -/
theorem crashB11_dom1_21 : xCrashB11.DomainAt 1 25 0 := by
  refine Or.inr ⟨fun s d' _ hs => (crashB11_no_switch hs).elim, Or.inl ⟨22, 0, rfl, ?_, ?_⟩⟩
  · exact Hb.sw (Or.inr (Or.inr (Or.inl ⟨0, 1, 0, freeEvB11, by omega, rfl, rfl, rfl, rfl⟩)))
  · intro t c₁ d' ht h1 h2
    obtain ⟨ht18, -, -, -⟩ := crashB11_spawn ht
    rcases ht18 with rfl | rfl
    · exact absurd (ofList_wellFormed_any.hbForward 22 9 h1) (by omega)
    · exact absurd (ofList_wellFormed_any.hbForward 22 22 h1) (Nat.lt_irrefl 22)

/-- The timing-cell state at the nine tick indices of the
    crash-scoped execution is `0` on hardware with a zero timing
    cell. -/
theorem crashB11_uarch {hw : Hw} (htc : ∀ d, hw.timingCell d = 0) {i : Nat}
    (hi : i ∈ [1, 3, 6, 8, 12, 14, 17, 19, 22, 10, 16, 21, 23, 26]) :
    xCrashB11.uarchAt i (hw.timingCell 0) = 0 := by
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> rw [htc 0] <;> rfl

/-- Timing-cell state at tick index `3`. -/
theorem crashB11_uarch3 {hw : Hw} (htc : ∀ d, hw.timingCell d = 0) :
    xCrashB11.uarchAt 3 (hw.timingCell 0) = 0 :=
  crashB11_uarch htc (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Timing-cell state at tick index `6`. -/
theorem crashB11_uarch6 {hw : Hw} (htc : ∀ d, hw.timingCell d = 0) :
    xCrashB11.uarchAt 6 (hw.timingCell 0) = 0 :=
  crashB11_uarch htc (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- Timing-cell state at tick index `8`. -/
theorem crashB11_uarch8 {hw : Hw} (htc : ∀ d, hw.timingCell d = 0) :
    xCrashB11.uarchAt 8 (hw.timingCell 0) = 0 :=
  crashB11_uarch htc (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- Timing-cell state at tick index `12`. -/
theorem crashB11_uarch12 {hw : Hw} (htc : ∀ d, hw.timingCell d = 0) :
    xCrashB11.uarchAt 12 (hw.timingCell 0) = 0 :=
  crashB11_uarch htc (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- Timing-cell state at tick index `14`. -/
theorem crashB11_uarch14 {hw : Hw} (htc : ∀ d, hw.timingCell d = 0) :
    xCrashB11.uarchAt 14 (hw.timingCell 0) = 0 :=
  crashB11_uarch htc (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))))

/-- Timing-cell state at tick index `17`. -/
theorem crashB11_uarch17 {hw : Hw} (htc : ∀ d, hw.timingCell d = 0) :
    xCrashB11.uarchAt 17 (hw.timingCell 0) = 0 :=
  crashB11_uarch htc (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))

/-- Timing-cell state at tick index `19`. -/
theorem crashB11_uarch19 {hw : Hw} (htc : ∀ d, hw.timingCell d = 0) :
    xCrashB11.uarchAt 19 (hw.timingCell 0) = 0 :=
  crashB11_uarch htc (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))))))

/-- Timing-cell state at tick index `22`. -/
theorem crashB11_uarch22 {hw : Hw} (htc : ∀ d, hw.timingCell d = 0) :
    xCrashB11.uarchAt 22 (hw.timingCell 0) = 0 :=
  crashB11_uarch htc (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))

/-- Timing-cell state at tick index `10`. -/
theorem crashB11_uarch10 {hw : Hw} (htc : ∀ d, hw.timingCell d = 0) :
    xCrashB11.uarchAt 10 (hw.timingCell 0) = 0 :=
  crashB11_uarch htc (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (
    List.mem_cons_of_mem _ (List.mem_cons_self))))))))))

/-- Timing-cell state at tick index `16`. -/
theorem crashB11_uarch16 {hw : Hw} (htc : ∀ d, hw.timingCell d = 0) :
    xCrashB11.uarchAt 16 (hw.timingCell 0) = 0 :=
  crashB11_uarch htc (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))

/-- Timing-cell state at tick index `21`. -/
theorem crashB11_uarch21 {hw : Hw} (htc : ∀ d, hw.timingCell d = 0) :
    xCrashB11.uarchAt 21 (hw.timingCell 0) = 0 :=
  crashB11_uarch htc (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))

/-- Timing-cell state at tick index `23`. -/
theorem crashB11_uarch23 {hw : Hw} (htc : ∀ d, hw.timingCell d = 0) :
    xCrashB11.uarchAt 23 (hw.timingCell 0) = 0 :=
  crashB11_uarch htc (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (
    List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))

/-- Timing-cell state at tick index `26`. -/
theorem crashB11_uarch26 {hw : Hw} (htc : ∀ d, hw.timingCell d = 0) :
    xCrashB11.uarchAt 26 (hw.timingCell 0) = 0 :=
  crashB11_uarch htc (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))

end Gabbro.Core.Goal.M1.RefAB3
