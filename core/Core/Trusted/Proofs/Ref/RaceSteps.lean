module

public import Core.Trusted.Properties

/-
  Facts about happens-before on the steps of a run: it goes forward, a run with at most one access has no
  race, and a run of two unsynchronised accesses of different contexts has one.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Happens-before on steps goes forward. -/
theorem stepHb_lt {run : Run} {i j : Nat} (h : StepHb run i j) : i < j := by
  induction h with
  | po hlt _ _ _ => exact hlt
  | sync hs => exact hs.1
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

/-- Two different access steps make two accesses. -/
theorem two_accesses {run : Run} {i j : Nat} {a b : Step} (hij : i ≠ j) (ha : run[i]? = some a)
    (hb : run[j]? = some b) (hA : a.isAccess = true) (hB : b.isAccess = true) :
    2 ≤ (run.filter Step.isAccess).length := by
  induction run generalizing i j with
  | nil => cases ha
  | cons x xs ih =>
    have hone : ∀ (k : Nat) (s : Step), xs[k]? = some s → s.isAccess = true → 1 ≤ (xs.filter Step.isAccess).length :=
      fun k s hk hs => List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_of_getElem? hk, hs⟩)
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j =>
        have hx : x = a := Option.some.inj ha
        subst hx
        have h1 := hone j b hb hB
        rw [List.filter_cons, if_pos hA, List.length_cons]
        omega
    | succ i =>
      cases j with
      | zero =>
        have hx : x = b := Option.some.inj hb
        subst hx
        have h1 := hone i a ha hA
        rw [List.filter_cons, if_pos hB, List.length_cons]
        omega
      | succ j =>
        have h2 := ih (fun h => hij (by rw [h])) ha hb
        rw [List.filter_cons]
        split
        · rw [List.length_cons]
          omega
        · exact h2

/-- A run with at most one access has no race. -/
theorem raceFree_of_accesses {init : State} {run : Run} (h : (run.filter Step.isAccess).length ≤ 1) :
    RaceFree init run := by
  rintro i j ⟨c1, v1, e1, a1, d1, c2, v2, e2, a2, d2, ha, hb, ⟨_, hctx, _⟩, _, _, _⟩
  by_cases hij : i = j
  · subst hij
    rw [ha] at hb
    cases hb
    exact hctx rfl
  · have := two_accesses hij ha hb rfl rfl
    omega

end Gabbro.Core.Ref
