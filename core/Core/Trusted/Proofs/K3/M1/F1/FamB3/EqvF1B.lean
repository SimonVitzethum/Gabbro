module

public import Core.Trusted.Proofs.K3.M1.F1.FamB3.HeadDetB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB3

open Gabbro.Core.Ref
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Axiomatic

/-!
  Observational equivalence of executions at `p0` (assignment K3-B4): two executions with the
  same size, events, starting domains and durable region, agreeing program order below their
  size and hand-overs everywhere, are indistinguishable by every observation of machine B.
  Adversaries may pick executions differing only in program order outside the event range;
  such differences are invisible here.
-/

/-- Observational equivalence of executions: same size, events, domains and durable region,
    program order agreeing below the size, hand-overs agreeing everywhere. -/
def ExecEqv (x x' : Execution) : Prop :=
  x.size = x'.size ∧ (∀ i, x.event i = x'.event i) ∧ x.domain0 = x'.domain0 ∧
  x.durRegion = x'.durRegion ∧
  (∀ i j, i < x.size → j < x.size → (x.po i j ↔ x'.po i j)) ∧
  ∀ i j, x.handoff i j ↔ x'.handoff i j

/-- Observational equivalence is symmetric. -/
theorem ExecEqv.symm {x x' : Execution} (h : ExecEqv x x') : ExecEqv x' x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1.symm, (fun i => (h2 i).symm), h3.symm, h4.symm, ?_, ?_⟩
  · intro i j hi hj
    exact (h5 i j (by rw [h1]; exact hi) (by rw [h1]; exact hj)).symm
  · intro i j
    exact (h6 i j).symm

/-- Happens-before respects an index bound given bounds on program order and hand-overs. -/
theorem timelineBefore_agree {x x' : Execution} (hev : ∀ i, x.event i = x'.event i)
    (j : Nat) : x.timelineBefore j = x'.timelineBefore j := by
  simp only [Execution.timelineBefore]
  apply filterMap_congr_mem
  intro k _
  rw [hev k]

/-- The wall time of an index agrees under observational equivalence. -/
theorem wallAt_agree {x x' : Execution} (heqv : ExecEqv x x')
    (wall : List (Ctx × Nat) → Nat) (i : Nat) :
    x.wallAt wall i = x'.wallAt wall i := by
  obtain ⟨hsize, hev, -, -, -, -⟩ := heqv
  simp only [Execution.wallAt, hev, hsize, timelineBefore_agree hev]

/-- The shared timing-cell changes agree under observational equivalence. -/
theorem sharedSeen_agree {x x' : Execution} (heqv : ExecEqv x x')
    (shared : Nat → Bool) (wall : List (Ctx × Nat) → Nat) :
    x.sharedSeen shared wall = x'.sharedSeen shared wall := by
  obtain ⟨hsize, hev, -, -, -, -⟩ := heqv
  have hu : ∀ j, j ≤ x.size → ∀ cell, x.uarchAt j cell = x'.uarchAt j cell :=
    uarchAt_eq_of_event_eq (fun i hi => hev i)
  simp only [Execution.sharedSeen, hsize]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi2 : i < x.size := by
    have := List.mem_range.mp hi
    omega
  simp only [timelineBefore_agree hev]
  congr 1
  funext cell
  show (if shared cell then some (x.uarchAt (i + 1) cell) else none) =
    (if shared cell then some (x'.uarchAt (i + 1) cell) else none)
  rw [hu (i + 1) (by omega) cell]

/-- Enabledness agrees under observational equivalence. -/
theorem enabledB_agree {x x' : Execution} (heqv : ExecEqv x x')
    {E : Execution → Prop} {c : Ctx} : EnabledB E x c ↔ EnabledB E x' c := by
  obtain ⟨hsize, hev, hdom0, -, hpoeq, hhandEq⟩ := heqv
  constructor <;> rintro ⟨y, e, hEy, hExt, hsz, hev1, hctx, hacts⟩
  · refine ⟨y, e, hEy, ⟨by omega, by rw [← hdom0]; exact hExt.2.1, ?_, ?_⟩, by omega, ?_,
      hctx, hacts⟩
    · intro i hi
      rw [← hev i]
      exact hExt.2.2.1 i (by rw [hsize]; exact hi)
    · intro i j hi hj
      exact ⟨⟨fun h => (hpoeq i j (by rw [hsize]; exact hi) (by rw [hsize]; exact hj)).mp
        ((hExt.2.2.2 i j (by rw [hsize]; exact hi) (by rw [hsize]; exact hj)).1.mp h),
        fun h => (hExt.2.2.2 i j (by rw [hsize]; exact hi) (by rw [hsize]; exact hj)).1.mpr
        ((hpoeq i j (by rw [hsize]; exact hi) (by rw [hsize]; exact hj)).mpr h)⟩,
        ⟨fun h => (hhandEq i j).mp
        ((hExt.2.2.2 i j (by rw [hsize]; exact hi) (by rw [hsize]; exact hj)).2.mp h),
        fun h => (hExt.2.2.2 i j (by rw [hsize]; exact hi) (by rw [hsize]; exact hj)).2.mpr
        ((hhandEq i j).mpr h)⟩⟩
    · rw [← hsize]
      exact hev1
  · refine ⟨y, e, hEy, ⟨by omega, by rw [hdom0]; exact hExt.2.1, ?_, ?_⟩, by omega, ?_,
      hctx, hacts⟩
    · intro i hi
      rw [hev i]
      exact hExt.2.2.1 i (by rw [← hsize]; exact hi)
    · intro i j hi hj
      exact ⟨⟨fun h => (hpoeq i j hi hj).mpr
        ((hExt.2.2.2 i j (by rw [← hsize]; exact hi) (by rw [← hsize]; exact hj)).1.mp h),
        fun h => (hExt.2.2.2 i j (by rw [← hsize]; exact hi)
        (by rw [← hsize]; exact hj)).1.mpr ((hpoeq i j hi hj).mp h)⟩,
        ⟨fun h => (hhandEq i j).mpr
        ((hExt.2.2.2 i j (by rw [← hsize]; exact hi) (by rw [← hsize]; exact hj)).2.mp h),
        fun h => (hExt.2.2.2 i j (by rw [← hsize]; exact hi)
        (by rw [← hsize]; exact hj)).2.mpr ((hhandEq i j).mp h)⟩⟩
    · rw [hsize]
      exact hev1

/-- The timed observations of a family execution agree under observational equivalence. -/
theorem lowOutputs_agree_f1 {head lbl ch : Nat} {qlab : Nat → Nat} {x x' : Execution}
    (heqv : ExecEqv x x')
    (hform : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e)
    {hw : Hw} {outside conf : Ctx → Bool} {clearance : Ctx → Nat}
    {release : Ctx → Nat → Bool} {level : Nat → Nat} {isolated : Nat → Bool} {ℓ : Nat} :
    x.lowOutputs hw outside conf clearance release level isolated ℓ =
      x'.lowOutputs hw outside conf clearance release level isolated ℓ := by
  have hsize := heqv.1
  have hev := heqv.2.1
  simp only [Execution.lowOutputs, hsize]
  apply flatMap_congr_mem
  intro i hi
  rw [hev i]
  cases hxi : x'.event i with
  | none =>
      simp only [Execution.obsOf, Execution.viewOf, hev, hxi, ↓reduceCtorEq,
          Option.toList_none, List.map_nil, List.nil_append]
  | some e =>
      have hfe : f1BEventForm head lbl ch qlab e := hform i e (by rw [hev i]; exact hxi)
      rcases hfe with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -⟩ | rfl |
        ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
      · simp only [Execution.obsOf, Execution.viewOf, hev, hxi, ↓reduceCtorEq,
          Option.toList_none, List.map_nil, List.nil_append,
          wallAt_agree heqv]
      all_goals simp only [Execution.obsOf, Execution.viewOf, hev, hxi, ↓reduceCtorEq,
          Option.toList_none, List.map_nil, List.nil_append, wallAt_agree heqv]

/-- The timed inputs of a family execution agree under observational equivalence. -/
theorem lowInputs_agree_f1 {head lbl ch : Nat} {qlab : Nat → Nat} {x x' : Execution}
    (heqv : ExecEqv x x')
    (hform : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e)
    {outside : Ctx → Bool} {clearance : Ctx → Nat} {wall : List (Ctx × Nat) → Nat} {isolated : Nat → Bool}
    {ℓ : Nat} :
    x.lowInputs outside clearance wall isolated ℓ = x'.lowInputs outside clearance wall isolated ℓ := by
  have hsize := heqv.1
  have hev := heqv.2.1
  simp only [Execution.lowInputs, hsize]
  apply filterMap_congr_mem
  intro i hi
  rw [hev i]
  cases hxi : x'.event i with
  | none => simp only [Execution.inputOf, hev, hxi, ↓reduceCtorEq, Option.map_none, Option.map_some]
  | some e =>
      have hfe : f1BEventForm head lbl ch qlab e := hform i e (by rw [hev i]; exact hxi)
      rcases hfe with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -⟩ | rfl |
        ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
      · simp only [Execution.inputOf, hev, hxi, ↓reduceCtorEq, Option.map_none, Option.map_some]
      · simp only [Execution.inputOf, hev, hxi, ↓reduceCtorEq, Option.map_none, Option.map_some]
      · simp only [Execution.inputOf, hev, hxi, ↓reduceCtorEq, Option.map_none, Option.map_some]
      · by_cases hfl : Flows m.label ℓ <;>
          simp only [Execution.inputOf, hfl, ↓reduceIte, Option.map_none, Option.map_some,
            wallAt_agree heqv]
      · simp only [Execution.inputOf, wallAt_agree heqv, Option.map_none, Option.map_some]
      all_goals simp only [Execution.inputOf, hev, hxi, ↓reduceCtorEq, Option.map_none,
        Option.map_some, wallAt_agree heqv]

end Gabbro.Core.Goal.M1.FamB3
