module

public import Core.Trusted.Proofs.Ideal.IdealNonVacuous

/-
  Satisfiability of `IRun.split` in the style of the U2 pattern: context `1`'s unit is two invisible
  steps `x` and `y` that change only a timing cell (nothing they touch in the `touches` metric), and
  context `0`'s visible step `z` stands between them in the real run. The whole unit cannot be placed
  before or after `z` (the timing cell is not commutative), but splitting it at `z` keeps the order, so
  `equiv` and `Hoist` hold unchanged and the footprint premise of `split` is vacuous for `x` and `y`.
-/

@[expose] public section

namespace Gabbro.Core.IdealRun

/-- The labels of the split machine: `x` and `y` by context `1`, `z` by context `0`. -/
inductive SplitLabel where
  | x
  | y
  | z

/-- Steps of the split machine on states `(pc0, pc1, timing)`: `x` moves pc `1` from `0` to `1` and the
    timing cell `w` to `2w + 1`, `y` moves it from `1` to `2` and `w` to `3w + 5`, `z` moves pc `0` from
    `0` to `1` and `w` to `w + 10`. -/
def splitStep (s : Nat × Nat × Nat) (l : Option SplitLabel) (t : Nat × Nat × Nat) : Prop :=
  (s.2.1 = 0 ∧ l = some .x ∧ t = (s.1, 1, 2 * s.2.2 + 1)) ∨
  (s.2.1 = 1 ∧ l = some .y ∧ t = (s.1, 2, 3 * s.2.2 + 5)) ∨
  (s.1 = 0 ∧ l = some .z ∧ t = (1, s.2.1, s.2.2 + 10))

/-- The context of a step of the split machine. -/
def splitActor : Option SplitLabel → Option Nat
  | none => some 1
  | some .x => some 1
  | some .y => some 1
  | some .z => some 0

/-- The split machine: `x` and `y` are invisible and touch nothing; `z` is visible. -/
abbrev splitMachine : Impl where
  State := Nat × Nat × Nat
  Label := SplitLabel
  step := splitStep
  actor _ l := splitActor l
  visible l := match l with
    | none => false
    | some .x => false
    | some .y => false
    | some .z => true
  error _ := false
  touches _ _ := false

/-- The split machine is lawful: its equivalence is equality and it never forces or ends. -/
theorem splitMachine_lawful : splitMachine.Lawful := by
  refine ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c h hd l u hs ha; cases h; exact hd l u hs ha
  · intro a b l h u hs; cases h; exact ⟨l, u, rfl, hs, rfl, rfl⟩
  · intro l c h; cases h
  · intro l h; cases h
  · intro s l c h; cases h

/-- Satisfiable: a two-context run whose ideal witness uses `IRun.split` (context `1`'s unit `[x, y]`
    split around context `0`'s visible step `z`; `x` and `y` change only the timing cell). The real run
    `x, z, y` ends at timing `38`, and the split run shows `[z]` and ends there too. -/
theorem irun_split_erfuellbar :
    ∃ (t' : splitMachine.State) (obs : List (Option splitMachine.Label)),
      splitMachine.Lawful ∧ IRun splitMachine (fun c => ¬ Done splitMachine c t') []
        ((0, 0, 0) : Nat × Nat × Nat) obs t' ∧
      splitMachine.equiv t' ((1, 2, 38) : Nat × Nat × Nat) ∧
      Hoist splitMachine obs ([some .x, some .z, some .y].filter splitMachine.shown) ∧
      t' = ((1, 2, 38) : Nat × Nat × Nat) ∧ obs = [some .z] := by
  have hunit0 : IsUnit splitMachine 0 ((0, 1, 1) : Nat × Nat × Nat) [some .z]
      ((1, 1, 11) : Nat × Nat × Nat) := by
    refine ⟨List.cons_ne_nil _ _, ⟨1, ?_, Nat.le_refl _⟩, ?_⟩
    · exact .cons (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩) (.nil _)
    · intro l u hs hactor
      rcases hs with ⟨h1, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · cases h1
      · change (some 1 : Option Nat) = some 0 at hactor
        cases hactor
      · rfl
  have hseg1 : UnitPath splitMachine 1 (fun s l => splitMachine.actor s l = some 1 ∧
      splitMachine.error l = false ∨
      splitMachine.actor s l = none ∧ (splitMachine.error l = true ∨
        splitMachine.probe l = some 1 ∨ splitMachine.peek l = true ∨
        splitMachine.midCan s l 1 = true)) ((0, 0, 0) : Nat × Nat × Nat) [some .x]
      ((0, 1, 1) : Nat × Nat × Nat) 0 :=
    .cons (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (.nil _)
  have hseg2 : UnitPath splitMachine 1 (fun s l => splitMachine.actor s l = some 1 ∧
      splitMachine.error l = false ∨
      splitMachine.actor s l = none ∧ (splitMachine.error l = true ∨
        splitMachine.probe l = some 1 ∨ splitMachine.peek l = true ∨
        splitMachine.midCan s l 1 = true)) ((1, 1, 11) : Nat × Nat × Nat) [some .y]
      ((1, 2, 38) : Nat × Nat × Nat) 0 :=
    .cons (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩) (.nil _)
  have hmid : IRun splitMachine (fun _ => True) [1] ((0, 1, 1) : Nat × Nat × Nat) [some .z]
      ((1, 1, 11) : Nat × Nat × Nat) :=
    IRun.cons (.unit hunit0) (fun c hc hmem => by
      simp only [List.mem_singleton] at hmem
      subst hmem
      change (some 0 : Option Nat) = some 1 at hc
      cases hc) (.nil _ fun _ _ => True.intro)
  have hdone1 : Done splitMachine 1 ((1, 2, 38) : Nat × Nat × Nat) := by
    intro l u hs hactor
    rcases hs with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · cases h1
    · cases h1
    · change (some 0 : Option Nat) = some 1 at hactor
      cases hactor
  have hfp : ∀ l ∈ [some .x, some .y], splitMachine.visible l = false →
      ∀ x ∈ [some .z], ∀ a, splitMachine.touches l a = true →
        splitMachine.touches x a = false := fun l _ _ x _ a ha => by
          change (false : Bool) = true at ha
          cases ha
  refine ⟨((1, 2, 38) : Nat × Nat × Nat), [some .z], splitMachine_lawful, ?_, rfl, ?_, rfl, rfl⟩
  · exact IRun.split hseg1 (List.cons_ne_nil _ _) List.not_mem_nil hmid rfl hfp hseg2
      (List.cons_ne_nil _ _) (Nat.zero_le 1) hdone1
      (.nil _ fun c hc => absurd hc List.not_mem_nil)
  · exact Hoist.refl _

end Gabbro.Core.IdealRun
