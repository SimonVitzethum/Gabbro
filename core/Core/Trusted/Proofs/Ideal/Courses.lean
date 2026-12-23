module

public import Core.Trusted.Axiomatic.Behaviour
import Mathlib.Data.List.Sort

/- Facts on the course of a context through an execution: it is unique, and without a crash all of it is
   in start `0`. -/

@[expose] public section

namespace Gabbro.Core.IdealRun

open Gabbro.Core.Axiomatic

/-- A course is determined by its execution, context and start: two index lists with the same members
in increasing order are equal, and the untimed events then agree. -/
theorem courseIn_unique {x : Execution} {outside : Gabbro.Core.Ref.Ctx → Bool}
    {c : Gabbro.Core.Ref.Ctx} {n : Nat} {es es' : List Ev}
    (h₁ : x.CourseIn outside c n es) (h₂ : x.CourseIn outside c n es') : es = es' := by
  obtain ⟨is, hp1, hm1, hmap1⟩ := h₁
  obtain ⟨js, hp2, hm2, hmap2⟩ := h₂
  have hij : is = js := hp1.eq_of_mem_iff hp2 (fun a => (hm1 a).trans (hm2 a).symm)
  apply Function.Injective.list_map (fun a b h => Option.some.inj h)
  rw [← hmap1, hij, hmap2]

/-- An execution without a crash is all in start `0`. -/
theorem startOf_eq_zero {x : Execution}
    (hcr : ∀ k, x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm) (i : Nat) :
    x.startOf i = 0 := by
  classical
  have hf : (List.range x.size).filter (fun k => decide
      ((x.event k = some .crash ∨ x.event k = some .crashWarm) ∧ Hb x k i)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    simp only [List.mem_filter, List.mem_range] at hk
    have hk2 : (x.event k = some .crash ∨ x.event k = some .crashWarm) ∧ Hb x k i := by
      simpa only [decide_eq_true_eq] using hk.2
    exact Or.elim hk2.1 (fun h1 => (hcr k).1 h1) (fun h1 => (hcr k).2 h1)
  simp only [Execution.startOf, hf, List.length_nil]


end Gabbro.Core.IdealRun
