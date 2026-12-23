module

public import Core.Trusted.Goal.LegsS
public import Core.Trusted.Proofs.Ref.Owed

/-!
  The empty run and the empty traces keep their guarantees: no step, race or event stands in
  them, so `AllSteps` over `[]`, race freedom over `[]` and the run guarantees over `[]` hold,
  and no send or receipt stands in an empty trace on S.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- No step stands in the empty run. -/
theorem allSteps_nil (init : State) (P : State → Step → Prop) : AllSteps init [] P := by
  intro k st hk
  simp only [List.getElem?_nil] at hk
  cases hk

/-- No event stands in the empty execution. -/
theorem ofList_nil_event_false {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {i : Nat} {e : Ev}
    (hi : (Execution.ofList [] dom dur).event i = some e) : False := by
  have h0 := (List.getElem?_eq_some_iff.mp hi).1
  simp only [List.length_nil] at h0
  exact Nat.not_lt_zero i h0

/-- No race stands in the empty run. -/
theorem stepRace_nil (init : State) (i j : Nat) : ¬ StepRace init [] i j := by
  intro h
  simp only [StepRace, List.getElem?_nil, Option.bind_none, reduceCtorEq, false_and, and_false,
    exists_false, or_false] at h

/-- The empty run is race-free. -/
theorem raceFree_nil (init : State) : RaceFree init [] := by
  refine ⟨fun i j h => stepRace_nil init i j h, ?_, ?_, ?_, ?_, ?_⟩
  · intro i f c cap e shp hi
    simp only [List.getElem?_nil] at hi
    cases hi
  · intro i c d' z cz e shp hi
    simp only [List.getElem?_nil] at hi
    cases hi
  · intro w z c v ev a d cz e hi
    simp only [List.getElem?_nil] at hi
    cases hi
  · intro i f c d' cap e shp hi
    simp only [List.getElem?_nil] at hi
    cases hi
  · intro i f via cz e hi
    simp only [List.getElem?_nil] at hi
    cases hi

/-- The empty run keeps every guarantee of A. -/
theorem runGuarantees_nil (decl : Decl) (init : State) (hw : Hw) :
    RunGuarantees decl init [] hw := by
  refine ⟨allSteps_nil _ _, allSteps_nil _ _, leakFree_of_all (allSteps_nil _ _), allSteps_nil _ _,
    ⟨allSteps_nil _ _, ?_⟩, allSteps_nil _ _, allSteps_nil _ _, allSteps_nil _ _,
    allSteps_nil _ _, allSteps_nil _ _, raceFree_nil _, ?_,
    ⟨allSteps_nil _ _, ?_⟩, allSteps_nil _ _, ?_, allSteps_nil _ _, allSteps_nil _ _,
    (fun _ => allSteps_nil _ _), allSteps_nil _ _⟩
  · refine ⟨?_, ?_, ?_⟩
    · refine fun i j c₀ key₀ dest c₁ via₀ ev authBy₀ dur₀ hi => ?_
      simp only [List.getElem?_nil] at hi
      cases hi
    · refine fun i j c₀ key₀ dest c₂ a b dur₁ _ hi => ?_
      simp only [List.getElem?_nil] at hi
      cases hi
    · refine fun i j c₀ key₀ dest c₂ via hi => ?_
      simp only [List.getElem?_nil] at hi
      cases hi
  · intro d b _ j k _ _
    have ht : ∀ n : Nat, ([] : Run).take n = [] := fun n => by cases n <;> rfl
    have hkk : (init.after (([] : Run).take k)).archElapsed d =
        (init.after (([] : Run).take j)).archElapsed d := by rw [ht k, ht j]
    omega
  · intro i c p hi
    simp only [List.getElem?_nil] at hi
    cases hi
  · intro k hk
    simp only [List.getElem?_nil] at hk
    rcases hk with hk | hk <;> cases hk

/-- No send stands in the empty trace. -/
theorem waitsGroup_noSendsOn (img : S.SImage) (i ch v : Nat) :
    ¬ S.SendsOn img [] i ch v := by
  rintro ⟨k, q, s, n, args, r, ps, hi, -⟩
  simp only [List.getElem?_nil] at hi
  cases hi

/-- No receipt stands in the empty trace. -/
theorem waitsGroup_noRecvsOn (img : S.SImage) (j ch v : Nat) :
    ¬ S.RecvsOn img [] j ch v := by
  rintro ⟨k, l, h, -⟩
  rcases h with h | h
  · obtain ⟨s, n, args, r, ps, hi, -, -, -⟩ := h
    simp only [List.getElem?_nil] at hi; cases hi
  · obtain ⟨s, t, hi, -, -, -, -⟩ := h
    simp only [List.getElem?_nil] at hi; cases hi


end Gabbro.Core.Goal
