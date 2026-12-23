module

public import Core.Trusted.Proofs.Ideal.Whole
public import Core.Trusted.Goal.Legs2
public import Core.Trusted.Platform.S.IdealS

/-
  `WholeUnits` on machines. The machines A, B and S meet the premises of `whole_contiguous`. Contexts that alternate at
  every hidden step on registers and shared timing cells have whole units on A and on B (`implOf_registers`,
  `implB_registers`); a foreign access inside a unit is refused (`race_not_refines`).
-/

@[expose] public section

namespace Gabbro.Core.IdealRun

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

/-- One context, one visible step from `0` to `1`. -/
abbrev oneStep : Impl where
  State := Nat
  Label := Unit
  step s l t := s = 0 ∧ l = some () ∧ t = 1
  actor _ := some 0
  visible l := l.isSome
  ends _ _ := false
  touches _ _ _ := true

theorem oneStep_refines : RefinesIdeal oneStep (0 : Nat) := by
  have key : ∀ (s : oneStep.State) tr t, Path oneStep s tr t →
      ∀ (i : Nat) x, tr[i]? = some x → oneStep.visible x.2 = true := by
    intro s tr t h
    induction h with
    | nil => intro i x h; cases h
    | cons hs _ ih =>
        intro i x h
        cases i with
        | zero =>
            cases h
            obtain ⟨-, rfl, -⟩ := hs
            rfl
        | succ i => exact ih i x h
  intro tr t hp c i j a x y hi _ _ hv
  rw [key _ _ _ hp i x hi] at hv
  cases hv

/-- The labels of the race machine: `a` by context 0, `b v` by context 1 showing the value `v`. -/
inductive RaceLabel where
  | a
  | b (v : Nat)

/-- Context 0 shows `a` (pc 0 to 1), then silently sets `x := 1` (pc 1 to 2); context 1 shows `x` once. The
    state is `(x, pc0, pc1)`. -/
def raceStep (s : Nat × Nat × Nat) (l : Option RaceLabel) (t : Nat × Nat × Nat) : Prop :=
  (s.2.1 = 0 ∧ l = some .a ∧ t = (s.1, 1, s.2.2)) ∨
  (s.2.1 = 1 ∧ l = none ∧ t = (1, 2, s.2.2)) ∨
  (s.2.2 = 0 ∧ l = some (.b s.1) ∧ t = (s.1, s.2.1, 1))

/-- The race machine. -/
abbrev race : Impl where
  State := Nat × Nat × Nat
  Label := RaceLabel
  step := raceStep
  actor l := match l with | some (.b _) => some 1 | _ => some 0
  visible l := l.isSome
  ends _ _ := false
  touches _ l a := match l with | some .a => false | _ => a == 0

/-- The run showing `a` and then the old value of `x` before the silent write of the same unit is refused. -/
theorem race_not_refines : ¬ RefinesIdeal race ((0, 0, 0) : Nat × Nat × Nat) := by
  intro h
  have hp : Path race (0, 0, 0) [((0, 0, 0), some .a), ((0, 1, 0), some (.b 0)), ((0, 1, 1), none)] (1, 2, 1) :=
    .cons (Or.inl ⟨rfl, rfl, rfl⟩) (.cons (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      (.cons (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (.nil _)))
  refine not_whole (c := 0) (i := 2) (j := 1) (a := 0) rfl rfl rfl rfl ?_ rfl rfl ?_ (h _ _ hp)
  · rintro (h1 | h1) <;> cases h1
  · intro k z _ hk; omega

/-- Machine A meets the premises of `whole_contiguous`. -/
theorem implOf_tame (code : Code) (decl : Decl) (hw : Hw) : Tame (implOf code decl hw) where
  completes _ _ h := by cases h
  ends l c h := by
    rcases l with _ | ⟨e, b⟩
    · cases h
    · cases e with
      | act d r v du ce w rd =>
          cases r with
          | none => cases h
          | some r => cases r <;> first | exact Or.inr rfl | cases h
      | _ => exact Or.inl rfl

/-- Machine B meets the premises of `whole_contiguous`. -/
theorem implB_tame (E : Execution → Prop) (outside : Ctx → Bool) (dur : Option (Nat × Nat)) :
    Tame (implB E outside dur) where
  completes _ _ h := by cases h
  ends l c h := by
    rcases l with _ | ⟨e, b⟩
    · cases h
    · cases e <;> first | exact Or.inr rfl | exact Or.inl rfl | cases h

/-- Machine S meets the premises of `whole_contiguous`. -/
theorem implS_tame (img : S.SImage) (os : S.Os) (hw : S.SHw) : Tame (S.implS img os hw) where
  completes l c h := by
    rcases l with _ | ⟨e, b⟩
    · cases h
    · cases e <;> first | rfl | cases h
  ends l c h := by
    rcases l with _ | ⟨e, b⟩
    · cases h
    · cases e <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h

/-- A hidden step of A without a reference step: it works on registers and on the timing cell of its domain only. -/
def RegisterStep (l : Option (CEv × Bool)) : Prop :=
  ∀ c r v du ce w rd b, l = some (.act c r v du ce w rd, b) → r = none

/-- However often contexts alternate at hidden register steps that share a timing cell, A's run has whole units: the
    contexts may be any number, and the run may stop anywhere. -/
theorem implOf_registers {code : Code} {decl : Decl} {hw : Hw} {tr : List (CSys × Option (CEv × Bool))}
    (h : ∀ x ∈ tr, (implOf code decl hw).visible x.2 = false → RegisterStep x.2) :
    WholeUnits (implOf code decl hw) tr := by
  refine whole_of_untouching fun x hx c ha hv a => ?_
  have hr := h x hx hv
  obtain ⟨s, l⟩ := x
  rcases l with _ | ⟨e, b⟩
  · rfl
  · cases e with
    | act d r v du ce w rd => cases hr _ _ _ _ _ _ _ _ rfl; rfl
    | _ => cases ha

/-- An event of B that is not on memory: a tick, a touch of the timing cell or a clause. -/
def Ev.registerEv : Ev → Bool
  | .tick .. | .touch .. | .clause .. => true
  | _ => false

/-- However often contexts alternate at the ticks and touches of hidden register steps, B's run has whole units. -/
theorem implB_registers {E : Execution → Prop} {outside : Ctx → Bool} {dur : Option (Nat × Nat)}
    {tr : List (List Ev × Option (Ev × Bool))}
    (h : ∀ x ∈ tr, ∀ e b, x.2 = some (e, b) → (implB E outside dur).visible x.2 = false →
      Ev.registerEv e = true) : WholeUnits (implB E outside dur) tr := by
  refine whole_of_untouching fun x hx c ha hv a => ?_
  obtain ⟨s, l⟩ := x
  rcases l with _ | ⟨e, b⟩
  · rfl
  · have hr := h _ hx e b rfl hv
    cases e <;> first | rfl | cases hr

end Gabbro.Core.IdealRun
