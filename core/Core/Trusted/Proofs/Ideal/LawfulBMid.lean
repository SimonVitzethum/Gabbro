module

public import Core.Trusted.Proofs.Ideal.LawfulBMidB
public import Core.Trusted.Proofs.Ideal.Complete
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Sort

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref
open Gabbro.Core.IdealRun

/-- Satisfiable: the pair of executions `[endCtx 0, tick, touch, recv 0 m]` and `[endCtx 0, tick, touch]`
both are complete and crash-free, their inputs agree (`θ = id`, the trailing answer is an input at the
end of the view), and as a two-run execution set they satisfy `DeterministicRuns`: both courses are
`[endCtx 0]`, since a course ends at its context's end and the later answer is input without course
effect. -/
theorem trailingRecv_erfuellbar :
    ∃ x y : Execution,
      x = Execution.ofList [Ev.endCtx 0 0, Ev.tick 0 1 false, Ev.touch 0 0 0, Ev.recv 0 ⟨0, 0, 0⟩]
          (fun _ => 0) ∧
      y = Execution.ofList [Ev.endCtx 0 0, Ev.tick 0 1 false, Ev.touch 0 0 0] (fun _ => 0) ∧
      x.Complete (fun _ => false) ∧ y.Complete (fun _ => false) ∧
      (∀ i, x.event i ≠ some .crash ∧ x.event i ≠ some .crashWarm) ∧
      (∀ i, y.event i ≠ some .crash ∧ y.event i ≠ some .crashWarm) ∧
      InputsAgree (fun _ => false) x y 0 id ∧
      DeterministicRuns (fun z => z = x ∨ z = y) (fun _ => false) := by
  obtain ⟨x, y, hxdef, hydef,
      he0, he1, he2, he3, hf0, hf1, hf2, henx, heny, hcrx, hcry, hincx, hincy,
      hinpx, hinpy, hviewx, hviewy⟩ := trailingRecv_pre
  have hagree_all : ∀ (a b : Execution), (a = x ∨ a = y) → (b = x ∨ b = y) → ∀ n,
      InputsAgree (fun _ => false) a b n id := by
    intro a b ha hb n
    refine ⟨Function.injective_id, ?_⟩
    intro c vs vs' hva hvb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rw [hviewx c n vs hva, hviewx c n vs' hvb]
      by_cases hc : c = 0 ∧ n = 0
      · rw [if_pos hc]
        exact Or.inl ⟨[], by rw [List.append_nil]; rfl⟩
      · rw [if_neg hc]
        exact Or.inl ⟨[], by rw [List.append_nil]; rfl⟩
    · rw [hviewx c n vs hva, hviewy c n vs' hvb]
      by_cases hc : c = 0 ∧ n = 0
      · rw [if_pos hc, if_pos hc]
        exact Or.inr ⟨[some (Ev.recv 0 ⟨0, 0, 0⟩)], rfl⟩
      · rw [if_neg hc, if_neg hc]
        exact Or.inl ⟨[], List.append_nil _⟩
    · rw [hviewy c n vs hva, hviewx c n vs' hvb]
      by_cases hc : c = 0 ∧ n = 0
      · rw [if_pos hc, if_pos hc]
        exact Or.inl ⟨[some (Ev.recv 0 ⟨0, 0, 0⟩)], rfl⟩
      · rw [if_neg hc, if_neg hc]
        exact Or.inl ⟨[], List.append_nil _⟩
    · rw [hviewy c n vs hva, hviewy c n vs' hvb]
      by_cases hc : c = 0 ∧ n = 0
      · rw [if_pos hc]
        exact Or.inl ⟨[], by rw [List.append_nil]; rfl⟩
      · rw [if_neg hc]
        exact Or.inl ⟨[], by rw [List.append_nil]; rfl⟩
  have hagree : ∀ n, InputsAgree (fun _ => false) x y n id :=
    fun n => hagree_all x y (Or.inl rfl) (Or.inr rfl) n
  have hcompx : x.Complete (fun _ => false) := by
    intro c _ h
    obtain ⟨i, e, he, hctx, -⟩ := h
    have hc0 : c = 0 := by
      by_cases hi : i < 4
      · interval_cases i <;> simp only [he0, he1, he2, he3] at he <;>
          rw [← Option.some.inj he] at hctx <;> exact hctx.symm
      · rw [henx i (by omega)] at he; cases he
    subst hc0
    exact ⟨0, 0, Or.inl he0⟩
  have hcompy : y.Complete (fun _ => false) := by
    intro c _ h
    obtain ⟨i, e, he, hctx, -⟩ := h
    have hc0 : c = 0 := by
      by_cases hi : i < 3
      · interval_cases i <;> simp only [hf0, hf1, hf2] at he <;>
          rw [← Option.some.inj he] at hctx <;> exact hctx.symm
      · rw [heny i (by omega)] at he; cases he
    subst hc0
    exact ⟨0, 0, Or.inl hf0⟩
  have hcoursetr : ∀ (a b : Execution),
      (∀ c n i, a.InCourse (fun _ => false) c n i ↔ b.InCourse (fun _ => false) c n i) →
      (∀ c n i, a.InCourse (fun _ => false) c n i → a.event i = b.event i) →
      ∀ (c n : Nat) (es : List Ev), a.CourseIn (fun _ => false) c n es →
        b.CourseIn (fun _ => false) c n es := by
    intro a b hinc hev c n es hc
    obtain ⟨is, hp, hm, hmap⟩ := hc
    refine ⟨is, hp, fun i => (hm i).trans (hinc c n i), ?_⟩
    rw [← hmap]
    apply List.map_congr_left
    intro i hi
    rw [hev c n i ((hm i).mp hi)]
  have hcoursexy : ∀ (c n : Nat) (es : List Ev),
      x.CourseIn (fun _ => false) c n es → y.CourseIn (fun _ => false) c n es :=
    hcoursetr x y (fun c n i => (hincx c n i).trans (hincy c n i).symm)
      (fun c n i hi => by
        have h0 := ((hincx c n i).mp hi).2.2; subst h0; rw [he0, hf0])
  have hcourseyx : ∀ (c n : Nat) (es : List Ev),
      y.CourseIn (fun _ => false) c n es → x.CourseIn (fun _ => false) c n es :=
    hcoursetr y x (fun c n i => (hincy c n i).trans (hincx c n i).symm)
      (fun c n i hi => by
        have h0 := ((hincy c n i).mp hi).2.2; subst h0; rw [hf0, he0])
  have hren : ∀ (z : Execution),
      (∀ c n i, z.InCourse (fun _ => false) c n i ↔ (c = 0 ∧ n = 0 ∧ i = 0)) →
      z.event 0 = some (Ev.endCtx 0 0) →
      ∀ (c n : Nat) (es : List Ev), z.CourseIn (fun _ => false) c n es →
        es.map (Ev.renamed id) = es := by
    intro z hinc hz c n es hc
    obtain ⟨is, hp, hm, hmap⟩ := hc
    have hcong : es.map (Ev.renamed id) = es.map id := by
      apply List.map_congr_left
      intro e he
      have hsome : some e ∈ is.map (fun i => (z.event i).map Ev.untimed) := by
        rw [hmap]; exact List.mem_map.mpr ⟨e, he, rfl⟩
      obtain ⟨i, hi, hie⟩ := List.mem_map.mp hsome
      have h0 := ((hinc c n i).mp ((hm i).mp hi)).2.2
      subst h0
      rw [hz] at hie
      have hrfl : e = Ev.endCtx 0 0 := Option.some.inj hie.symm
      rw [hrfl]
      rfl
    rw [hcong, List.map_id]
  have hrenx : ∀ (c n : Nat) (es : List Ev), x.CourseIn (fun _ => false) c n es →
      es.map (Ev.renamed id) = es := hren x hincx he0
  have hreny : ∀ (c n : Nat) (es : List Ev), y.CourseIn (fun _ => false) c n es →
      es.map (Ev.renamed id) = es := hren y hincy hf0
  have hdet : DeterministicRuns (fun z => z = x ∨ z = y) (fun _ => false) := by
    intro x' y' hx' hy' n _
    refine ⟨id, hagree_all x' y' hx' hy' n, ?_⟩
    intro c es es' hc1 hc2
    have heq : es.map (Ev.renamed id) = es' := by
      rcases hx' with rfl | rfl
      · rcases hy' with rfl | rfl
        · rw [hrenx c n es hc1]; exact courseIn_unique hc1 hc2
        · rw [hrenx c n es hc1]; exact courseIn_unique hc1 (hcourseyx c n es' hc2)
      · rcases hy' with rfl | rfl
        · rw [hreny c n es hc1]; exact courseIn_unique (hcourseyx c n es hc1) hc2
        · rw [hreny c n es hc1]; exact courseIn_unique hc1 hc2
    exact ⟨Or.inl ⟨[], by rw [heq, List.append_nil]⟩, fun _ _ => heq,
      fun _ => ⟨[], by rw [List.append_nil]; exact heq.symm⟩,
      fun _ => ⟨[], by rw [List.append_nil]; exact heq⟩⟩
  exact ⟨x, y, hxdef, hydef, hcompx, hcompy, hcrx, hcry, hagree 0, hdet⟩

/-- Satisfiable, not vacuous: the same pair, with both courses `[endCtx 0]`, both runs crash-free,
    so context `0` ended in both runs and every premise of the per-context determinism clauses
    holds there. -/
theorem deterministicEnded_erfuellbar :
    ∃ x y : Execution, DeterministicRuns (fun z => z = x ∨ z = y) (fun _ => false) ∧
      (∃ es es' : List Ev, x.CourseIn (fun _ => false) 0 0 es ∧ y.CourseIn (fun _ => false) 0 0 es' ∧
        (∃ shp, Ev.endCtx 0 shp ∈ es) ∧ (∃ shp, Ev.endCtx 0 shp ∈ es') ∧
        (∀ i, x.event i ≠ some .crash ∧ x.event i ≠ some .crashWarm) ∧
        (∀ i, y.event i ≠ some .crash ∧ y.event i ≠ some .crashWarm)) := by
  obtain ⟨x, y, hxdef, hydef, he0, -, -, -, hf0, -, -, -, -, -, -, hincx, hincy, -, -, -, -⟩ :=
    trailingRecv_pre
  obtain ⟨x', y', hx'def, hy'def, -, -, hcrx, hcry, -, hdet⟩ := trailingRecv_erfuellbar
  have hxx : x = x' := hxdef.trans hx'def.symm
  have hyy : y = y' := hydef.trans hy'def.symm
  subst hxx
  subst hyy
  refine ⟨x, y, hdet, [Ev.endCtx 0 0], [Ev.endCtx 0 0], ?_, ?_,
    ⟨0, List.mem_singleton_self _⟩, ⟨0, List.mem_singleton_self _⟩, hcrx, hcry⟩
  · refine ⟨[0], List.pairwise_cons.mpr ⟨fun a ha => absurd ha List.not_mem_nil,
      List.Pairwise.nil⟩, ?_, ?_⟩
    · intro i
      simp only [List.mem_singleton]
      exact ⟨fun h => (hincx 0 0 i).mpr ⟨rfl, rfl, h⟩, fun h => ((hincx 0 0 i).mp h).2.2⟩
    · show [(x.event 0).map Ev.untimed] = [some (Ev.endCtx 0 0)]
      rw [he0]
      rfl
  · refine ⟨[0], List.pairwise_cons.mpr ⟨fun a ha => absurd ha List.not_mem_nil,
      List.Pairwise.nil⟩, ?_, ?_⟩
    · intro i
      simp only [List.mem_singleton]
      exact ⟨fun h => (hincy 0 0 i).mpr ⟨rfl, rfl, h⟩, fun h => ((hincy 0 0 i).mp h).2.2⟩
    · show [(y.event 0).map Ev.untimed] = [some (Ev.endCtx 0 0)]
      rw [hf0]
      rfl

end Gabbro.Core.Axiomatic
