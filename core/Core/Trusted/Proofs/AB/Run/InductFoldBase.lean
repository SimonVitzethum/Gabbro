module
public import Core.Trusted.Proofs.AB.Run.Sim
public import Core.Trusted.Proofs.AB.Run.Steps

/-
  The fold invariant and its first two step cases, split out of `InductFold` for size.
-/
@[expose] public section
namespace Gabbro.Core.AB
open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {ua : Nat → Nat}

/-- The outside-fold invariant at `τ` (zero registers and labels, following its events). -/
def FoldInv (x : Execution) (code : Code) (hw : Hw) (c₁ τ : Nat) : Prop :=
  ∃ t' evs, CtrlFold x code hw c₁ (TCtl.init code c₁) evs t' ∧
    t'.reg = (fun _ => 0) ∧ t'.lab = (fun _ => 0) ∧
    (∀ p ∈ evs, p.1 < τ ∧ x.event p.1 = some p.2 ∧
      ((p.2.ctx = c₁ ∧ p.2.ofHw = false) ∨ p.2 = .crash ∨ p.2 = .crashWarm)) ∧
    (∀ j e, x.event j = some e →
      ((e.ctx = c₁ ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm) → j < τ → (j, e) ∈ evs)

theorem fold_act_none {decl : Decl} {code : Code} {hw : Hw} {x : Execution} {c' c₁ τ d cell w : Nat} {rd : Bool}
    (hact : decl.outside c' = false) (hout1 : decl.outside c₁ = true)
    (hevtick : x.event τ = some (.tick c' d rd))
    (hevtouch : x.event (τ + 1) = some (.touch c' cell w))
    (hfold : FoldInv x code hw c₁ τ) : FoldInv x code hw c₁ (τ + 1 + 1) := by
  obtain ⟨t', evs, hfold', hreg', hlab', hmem', hcomp'⟩ := hfold
  refine ⟨t', evs, hfold', hreg', hlab', fun p hp => ⟨by have h1 := (hmem' p hp).1; omega,
    (hmem' p hp).2.1, (hmem' p hp).2.2⟩, ?_⟩
  intro j e' he' hcond hj1
  rcases (show j < τ ∨ j = τ ∨ j = τ + 1 from by omega) with hj | rfl | rfl
  · exact hcomp' j e' he' hcond hj
  · have hee := Option.some.inj (he'.symm.trans hevtick)
    subst hee
    have hcc : c' = c₁ := by
      rcases hcond with ⟨h1, -⟩ | h1 | h1
      · exact h1
      · cases h1
      · cases h1
    rw [hcc] at hact
    rw [hout1] at hact
    cases hact
  · have hee := Option.some.inj (he'.symm.trans hevtouch)
    subst hee
    have hcc : c' = c₁ := by
      rcases hcond with ⟨h1, -⟩ | h1 | h1
      · exact h1
      · cases h1
      · cases h1
    rw [hcc] at hact
    rw [hout1] at hact
    cases hact

theorem fold_act_some {decl : Decl} {code : Code} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    {dR : Option (Nat × Nat)} {c' c₁ τ d cell w : Nat} {rd : Bool} {r : Step}
    (hact : decl.outside c' = false) (hout1 : decl.outside c₁ = true)
    (hevτ : (readX dom dR ua run).event τ = some (readStep ((State.empty dom dR).after (run.take τ))
      (readRun (State.empty dom dR) [] (run.take τ)) r))
    (hevtick : (readX dom dR ua run).event (τ + 1) = some (.tick c' d rd))
    (hevtouch : (readX dom dR ua run).event (τ + 1 + 1) = some (.touch c' cell w))
    (hctx : (readStep ((State.empty dom dR).after (run.take τ))
      (readRun (State.empty dom dR) [] (run.take τ)) r).ctx = c')
    (hfold : FoldInv (readX dom dR ua run) code hw c₁ τ) :
    FoldInv (readX dom dR ua run) code hw c₁ (τ + 1 + 1 + 1) := by
  obtain ⟨t', evs, hfold', hreg', hlab', hmem', hcomp'⟩ := hfold
  by_cases hcrash : r = .crash
  · subst hcrash
    refine ⟨TCtl.init code c₁, evs ++ [(τ, .crash)],
      ctrlFold_append hfold' (CtrlFold.cons (CtrlStep.crash (t' := TCtl.init code c₁) (Or.inr rfl)) CtrlFold.nil),
      rfl, rfl, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨h1, h2, h3⟩ := hmem' p hp
        exact ⟨by omega, h2, h3⟩
      · rw [List.mem_singleton.mp hp]
        exact ⟨by omega, hevτ, Or.inr (Or.inl rfl)⟩
    · intro j e' he' hcond hj1
      rcases (show j < τ ∨ j = τ ∨ j = τ + 1 ∨ j = τ + 1 + 1 from by omega) with hj | rfl | rfl | rfl
      · exact List.mem_append_left _ (hcomp' j e' he' hcond hj)
      · have hee : e' = .crash := Option.some.inj (he'.symm.trans hevτ)
        subst hee
        exact List.mem_append_right _ (List.mem_singleton_self _)
      · have hee := Option.some.inj (he'.symm.trans hevtick)
        subst hee
        have hcc : c' = c₁ := by
          rcases hcond with ⟨h1, -⟩ | h1 | h1
          · exact h1
          · cases h1
          · cases h1
        rw [hcc] at hact
        rw [hout1] at hact
        cases hact
      · have hee := Option.some.inj (he'.symm.trans hevtouch)
        subst hee
        have hcc : c' = c₁ := by
          rcases hcond with ⟨h1, -⟩ | h1 | h1
          · exact h1
          · cases h1
          · cases h1
        rw [hcc] at hact
        rw [hout1] at hact
        cases hact
  by_cases hcwarm : r = .crashWarm
  · subst hcwarm
    refine ⟨TCtl.init code c₁, evs ++ [(τ, .crashWarm)],
      ctrlFold_append hfold' (CtrlFold.cons (CtrlStep.crashWarm (t' := TCtl.init code c₁) (Or.inr rfl)) CtrlFold.nil),
      rfl, rfl, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨h1, h2, h3⟩ := hmem' p hp
        exact ⟨by omega, h2, h3⟩
      · rw [List.mem_singleton.mp hp]
        exact ⟨by omega, hevτ, Or.inr (Or.inr rfl)⟩
    · intro j e' he' hcond hj1
      rcases (show j < τ ∨ j = τ ∨ j = τ + 1 ∨ j = τ + 1 + 1 from by omega) with hj | rfl | rfl | rfl
      · exact List.mem_append_left _ (hcomp' j e' he' hcond hj)
      · have hee : e' = .crashWarm := Option.some.inj (he'.symm.trans hevτ)
        subst hee
        exact List.mem_append_right _ (List.mem_singleton_self _)
      · have hee := Option.some.inj (he'.symm.trans hevtick)
        subst hee
        have hcc : c' = c₁ := by
          rcases hcond with ⟨h1, -⟩ | h1 | h1
          · exact h1
          · cases h1
          · cases h1
        rw [hcc] at hact
        rw [hout1] at hact
        cases hact
      · have hee := Option.some.inj (he'.symm.trans hevtouch)
        subst hee
        have hcc : c' = c₁ := by
          rcases hcond with ⟨h1, -⟩ | h1 | h1
          · exact h1
          · cases h1
          · cases h1
        rw [hcc] at hact
        rw [hout1] at hact
        cases hact
  refine ⟨t', evs, hfold', hreg', hlab', fun p hp => ⟨by have h1 := (hmem' p hp).1; omega,
    (hmem' p hp).2.1, (hmem' p hp).2.2⟩, ?_⟩
  intro j e' he' hcond hj1
  rcases (show j < τ ∨ j = τ ∨ j = τ + 1 ∨ j = τ + 1 + 1 from by omega) with hj | rfl | rfl | rfl
  · exact hcomp' j e' he' hcond hj
  · have hee :=
      Option.some.inj (he'.symm.trans hevτ)
    subst hee
    have hcc : c' = c₁ := by
      rcases hcond with ⟨h1, -⟩ | h1 | h1
      · rw [hctx] at h1
        exact h1
      · exfalso
        cases r <;> first | exact absurd rfl hcrash | exact absurd rfl hcwarm | (cases h1)
      · exfalso
        cases r <;> first | exact absurd rfl hcrash | exact absurd rfl hcwarm | (cases h1)
    rw [hcc] at hact
    rw [hout1] at hact
    cases hact
  · have hee := Option.some.inj (he'.symm.trans hevtick)
    subst hee
    have hcc : c' = c₁ := by
      rcases hcond with ⟨h1, -⟩ | h1 | h1
      · exact h1
      · cases h1
      · cases h1
    rw [hcc] at hact
    rw [hout1] at hact
    cases hact
  · have hee := Option.some.inj (he'.symm.trans hevtouch)
    subst hee
    have hcc : c' = c₁ := by
      rcases hcond with ⟨h1, -⟩ | h1 | h1
      · exact h1
      · cases h1
      · cases h1
    rw [hcc] at hact
    rw [hout1] at hact
    cases hact

end Gabbro.Core.AB
