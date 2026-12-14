module

public import Core.Trusted.Proofs.Ideal.IdealNonVacuous

/-
  Satisfiability of `IRun.split`: the race machine's stale run (context `0` shows `a`, then silently
  sets `x`; context `1` shows the old value) has a `RefinesIdeal` witness only by splitting context
  `0`'s unit around context `1`'s unit. The witness below is built with the `split` constructor and
  the segments stand in the run's order, so `equiv` and `Hoist` hold unchanged.
-/

@[expose] public section

namespace Gabbro.Core.IdealRun

/-- Satisfiable: a two-context run whose ideal witness uses `IRun.split` (context `0`'s unit
    `[a, silent]` split around context `1`'s unit showing the old value). -/
theorem irun_split_erfuellbar :
    ∃ (t' : race.State) (obs : List (Option race.Label)),
      race.Lawful ∧ IRun race (fun c => ¬ Done race c t') [] ((0, 0, 0) : Nat × Nat × Nat) obs t' ∧
      race.equiv t' ((1, 2, 1) : Nat × Nat × Nat) ∧
      Hoist race obs ([some .a, some (.b 0), none].filter race.shown) ∧
      t' = ((1, 2, 1) : Nat × Nat × Nat) ∧ obs = [some .a, some (.b 0)] := by
  have hunit1 : IsUnit race 1 ((0, 1, 0) : Nat × Nat × Nat) [some (.b 0)] ((0, 1, 1) : Nat × Nat × Nat) := by
    refine ⟨List.cons_ne_nil _ _, ⟨1, ?_, Nat.le_refl _⟩, ?_⟩
    · exact .cons (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩) (.nil _)
    · intro l u hs hactor
      rcases hs with ⟨h1, _, _⟩ | ⟨h1, rfl, _⟩ | ⟨h1, _, _⟩
      · cases h1
      · change (some 0 : Option Nat) = some 1 at hactor
        cases hactor
      · cases h1
  have hseg1 : UnitPath race 0 (fun s l => race.actor s l = some 0 ∧ race.error l = false ∨
      race.actor s l = none ∧ (race.error l = true ∨ race.probe l = some 0 ∨ race.peek l = true ∨
        race.midCan s l 0 = true)) ((0, 0, 0) : Nat × Nat × Nat) [some .a] ((0, 1, 0) : Nat × Nat × Nat) 1 :=
    .cons (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (.nil _)
  have hseg2 : UnitPath race 0 (fun s l => race.actor s l = some 0 ∧ race.error l = false ∨
      race.actor s l = none ∧ (race.error l = true ∨ race.probe l = some 0 ∨ race.peek l = true ∨
        race.midCan s l 0 = true)) ((0, 1, 1) : Nat × Nat × Nat) [none] ((1, 2, 1) : Nat × Nat × Nat) 0 :=
    .cons (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩) (.nil _)
  have hmid : IRun race (fun _ => True) [0] ((0, 1, 0) : Nat × Nat × Nat) [some (.b 0)]
      ((0, 1, 1) : Nat × Nat × Nat) :=
    IRun.cons (.unit hunit1) (fun c hc hmem => by
      simp only [List.mem_singleton] at hmem
      subst hmem
      change (some 1 : Option Nat) = some 0 at hc
      cases hc) (.nil _ fun _ _ => True.intro)
  have hdone0 : Done race 0 ((1, 2, 1) : Nat × Nat × Nat) := by
    intro l u hs _
    rcases hs with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> cases h1
  refine ⟨((1, 2, 1) : Nat × Nat × Nat), [some .a, some (.b 0)], race_lawful, ?_, rfl, ?_, rfl, rfl⟩
  · exact IRun.split hseg1 (List.cons_ne_nil _ _) List.not_mem_nil hmid rfl hseg2
      (List.cons_ne_nil _ _) (Nat.le_refl 1) hdone0
      (.nil _ fun c hc => absurd hc List.not_mem_nil)
  · exact Hoist.refl _

end Gabbro.Core.IdealRun
