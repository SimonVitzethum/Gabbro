module

public import Core.Trusted.Proofs.Runs.SecureAEndSteps
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Ref

theorem enabledEnd_aSState (j : Nat) (hj : j ≤ 7) (c : Ctx) :
    Enabled aEndCode declIso hwEnd (aSState j) c ↔ c = 0 := by
  interval_cases j
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_end hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, endStepS1⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_end hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, endStepSTake1⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_end hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, endStepS3⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_end hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, endStepS4⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_end hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, endStepS5⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_end hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, endStepS6⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_end hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, endStepS7⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_end hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, endStepS⟩

theorem enabledEnd_aZState (j : Nat) (hj : j ≤ 10) (c : Ctx) :
    Enabled aEndCode declIso hwEnd (aZState j) c ↔ c = 0 := by
  interval_cases j
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_end hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, endStepZ1⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_end hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, endStepZTake1⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_end hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, endStepZ3⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_end hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, endStepZ4⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_end hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, endStepZ5⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_end hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, endStepZ6⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_end hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, endStepZ7⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_end hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, endStepZ8⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_end hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, endStepZ9⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_end hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, endStepZ10⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_end hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, endStepZ⟩
open Classical in

/-- No context can act in the stopped secret state: its context has ended, and no other is started. -/
theorem notEnabled_endS (c : Ctx) : ¬ Enabled aEndCode declIso hwEnd aEndS c := by
  rintro ⟨r, v, d, cell, w, t, hstep⟩
  have hs := started_of_act_end hstep
  cases c with
  | zero =>
    have hended : aEndS.ref.ended 0 = true := rfl
    cases hstep with
    | act _ _ _ hend _ _ _ => rw [hended] at hend; cases hend
  | succ n => cases hs

/-- No context can act in the stopped zeroed state. -/
theorem notEnabled_endZ (c : Ctx) : ¬ Enabled aEndCode declIso hwEnd aEndZ c := by
  rintro ⟨r, v, d, cell, w, t, hstep⟩
  have hs := started_of_act_end hstep
  cases c with
  | zero =>
    have hended : aEndZ.ref.ended 0 = true := rfl
    cases hstep with
    | act _ _ _ hend _ _ _ => rw [hended] at hend; cases hend
  | succ n => cases hs

/-- The observer time of every secret state is `0`, as under `hwIso`. -/
theorem obsTimeA_endSState (j : Nat) (hj : j ≤ 7) : obsTimeA declIso hwEnd 0 (aSState j) = 0 :=
  obsTimeA_isoS j hj

/-- The observer time of every zeroed state is `0`, as under `hwIso`. -/
theorem obsTimeA_endZState (j : Nat) (hj : j ≤ 10) : obsTimeA declIso hwEnd 0 (aZState j) = 0 :=
  obsTimeA_isoZ j hj

/-- The observer time of the stopped secret state is `0`. -/
theorem obsTimeA_endS : obsTimeA declIso hwEnd 0 aEndS = 0 := by
  have hcond : ∀ p ∈ aEndS.timeline, Flows (declIso.level p.2.1) 0 → hwEnd.isolated p.2.1 = true :=
    fun p hp hfl => obsTimeA_iso_cond aEndS p hp hfl
  unfold obsTimeA
  rw [if_pos hcond]
  rfl

/-- The observer time of the stopped zeroed state is `0`. -/
theorem obsTimeA_endZ : obsTimeA declIso hwEnd 0 aEndZ = 0 := by
  have hcond : ∀ p ∈ aEndZ.timeline, Flows (declIso.level p.2.1) 0 → hwEnd.isolated p.2.1 = true :=
    fun p hp hfl => obsTimeA_iso_cond aEndZ p hp hfl
  unfold obsTimeA
  rw [if_pos hcond]
  rfl

/-- The observer time of the initial state is `0`: its timeline is empty. -/
theorem obsTimeA_aU0_end : obsTimeA declIso hwEnd 0 aU0 = 0 := by
  unfold obsTimeA
  rw [if_pos (fun p hp _ => by change p ∈ ([] : List (Ctx × Domain × Nat)) at hp; cases hp)]
  rfl

/-- A constant first block followed by a list whose first change differs, over A: the changes are the
    block's one change before the changes of the rest. -/
theorem changesOf_const_append {α : Type} {f : α} (a : α × Nat) (l l' : List (α × Nat))
    (h : ∀ x ∈ a :: l, x.1 = f)
    (hex : ∃ x rest, changesOf l' = x :: rest ∧ x.1 ≠ f) :
    changesOf ((a :: l) ++ l') = (f, a.2) :: changesOf l' := by
  induction l generalizing a with
  | nil =>
    obtain ⟨x, rest, hx, hxne⟩ := hex
    have haf : a.1 = f := h a (List.mem_cons_self)
    show changesOf (a :: l') = (f, a.2) :: changesOf l'
    rw [changesOf_cons_step, hx]
    dsimp only
    rw [if_neg (fun he : a.1 = x.1 => hxne (he.symm.trans haf)),
      show a = (f, a.2) from Prod.ext haf rfl]
  | cons b l ih =>
    have haf : a.1 = f := h a (List.mem_cons_self)
    show changesOf (a :: ((b :: l) ++ l')) = (f, a.2) :: changesOf l'
    rw [changesOf_cons_step, ih b (fun x hx => h x (List.mem_cons_of_mem a hx))]
    dsimp only
    rw [if_pos haf,
      show a = (f, a.2) from Prod.ext haf rfl]

/-- The context `0` can act, and no other, differs from the empty predicate. -/
theorem enabledNe_end : (fun c : Ctx => c = 0) ≠ (fun _ => False) := by
  intro h
  exact (Iff.of_eq (congrFun h 0)).mp rfl

/-- The change list of the ending secret run: context `0` can act until it stops, at observer time `0`. -/
theorem aEnabledChangesEndS :
    enabledChanges aEndCode declIso hwEnd aU0 0 aTrEndS = [((fun c => c = 0), 0), ((fun _ => False), 0)] := by
  set g : Nat → (Ctx → Prop) × Nat := fun j =>
    ((fun c => Enabled aEndCode declIso hwEnd (lastState aU0 (aTrEndS.take j)) c),
      obsTimeA declIso hwEnd 0 (lastState aU0 (aTrEndS.take j))) with hg
  have hmem : ∀ j, j ≤ 7 → (g j).1 = (fun c => c = 0) := by
    intro j hj
    show (fun c => Enabled aEndCode declIso hwEnd (lastState aU0 (aTrEndS.take j)) c) = (fun c => c = 0)
    funext c
    show Enabled aEndCode declIso hwEnd (lastState aU0 (aTrEndS.take j)) c = (c = 0)
    rw [lastState_aTrEndS j (by omega)]
    show Enabled aEndCode declIso hwEnd (aEndSState j) c = (c = 0)
    have hstate : aEndSState j = aSState j := by
      unfold aEndSState
      rw [if_neg (by omega)]
    rw [hstate]
    exact propext (enabledEnd_aSState j hj c)
  have hlast : g 8 = ((fun _ => False), 0) := by
    show ((fun c => Enabled aEndCode declIso hwEnd (lastState aU0 (aTrEndS.take 8)) c),
      obsTimeA declIso hwEnd 0 (lastState aU0 (aTrEndS.take 8))) = _
    rw [lastState_aTrEndS 8 (by omega)]
    show ((fun c => Enabled aEndCode declIso hwEnd aEndS c), obsTimeA declIso hwEnd 0 aEndS) = _
    exact Prod.ext (funext fun c => propext ⟨fun h => absurd h (notEnabled_endS c), fun h => h.elim⟩)
      obsTimeA_endS
  have hsplit : (List.range (8 + 1)).map g =
      ((g 0 :: (List.range 7).map (fun t => g (t + 1))) ++ [g 8]) := by
    rw [Gabbro.Core.Axiomatic.map_range_succ_cons, List.range_succ, List.map_append]
    rfl
  unfold enabledChanges enabledSeen
  show changesOf ((List.range (8 + 1)).map g) = _
  have hpre : ∀ x ∈ g 0 :: (List.range 7).map (fun t => g (t + 1)), x.1 = (fun c => c = 0) := by
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hmem 0 (by omega)
    · rw [List.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      exact hmem (t + 1) (by have ht' : t < 7 := List.mem_range.mp ht; omega)
  have hex : ∃ x rest, changesOf [g 8] = x :: rest ∧ x.1 ≠ (fun c => c = 0) := by
    refine ⟨g 8, [], rfl, ?_⟩
    rw [show (g 8).1 = (fun _ => False) from congrArg Prod.fst hlast]
    exact fun h => enabledNe_end h.symm
  rw [hsplit, changesOf_const_append _ _ _ hpre hex,
    show changesOf [g 8] = [g 8] from rfl,
    show (g 0).2 = 0 from obsTimeA_aU0_end, show g 8 = ((fun _ => False), 0) from hlast]

/-- The change list of the ending zeroed run, as in the secret run. -/
theorem aEnabledChangesEndZ :
    enabledChanges aEndCode declIso hwEnd aU0 0 aTrEndZ = [((fun c => c = 0), 0), ((fun _ => False), 0)] := by
  set g : Nat → (Ctx → Prop) × Nat := fun j =>
    ((fun c => Enabled aEndCode declIso hwEnd (lastState aU0 (aTrEndZ.take j)) c),
      obsTimeA declIso hwEnd 0 (lastState aU0 (aTrEndZ.take j))) with hg
  have hmem : ∀ j, j ≤ 10 → (g j).1 = (fun c => c = 0) := by
    intro j hj
    show (fun c => Enabled aEndCode declIso hwEnd (lastState aU0 (aTrEndZ.take j)) c) = (fun c => c = 0)
    funext c
    show Enabled aEndCode declIso hwEnd (lastState aU0 (aTrEndZ.take j)) c = (c = 0)
    rw [lastState_aTrEndZ j (by omega)]
    show Enabled aEndCode declIso hwEnd (aEndZState j) c = (c = 0)
    have hstate : aEndZState j = aZState j := by
      unfold aEndZState
      rw [if_neg (by omega)]
    rw [hstate]
    exact propext (enabledEnd_aZState j hj c)
  have hlast : g 11 = ((fun _ => False), 0) := by
    show ((fun c => Enabled aEndCode declIso hwEnd (lastState aU0 (aTrEndZ.take 11)) c),
      obsTimeA declIso hwEnd 0 (lastState aU0 (aTrEndZ.take 11))) = _
    rw [lastState_aTrEndZ 11 (by omega)]
    show ((fun c => Enabled aEndCode declIso hwEnd aEndZ c), obsTimeA declIso hwEnd 0 aEndZ) = _
    exact Prod.ext (funext fun c => propext ⟨fun h => absurd h (notEnabled_endZ c), fun h => h.elim⟩)
      obsTimeA_endZ
  have hsplit : (List.range (11 + 1)).map g =
      ((g 0 :: (List.range 10).map (fun t => g (t + 1))) ++ [g 11]) := by
    rw [Gabbro.Core.Axiomatic.map_range_succ_cons, List.range_succ, List.map_append]
    rfl
  unfold enabledChanges enabledSeen
  show changesOf ((List.range (11 + 1)).map g) = _
  have hpre : ∀ x ∈ g 0 :: (List.range 10).map (fun t => g (t + 1)), x.1 = (fun c => c = 0) := by
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hmem 0 (by omega)
    · rw [List.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      exact hmem (t + 1) (by have ht' : t < 10 := List.mem_range.mp ht; omega)
  have hex : ∃ x rest, changesOf [g 11] = x :: rest ∧ x.1 ≠ (fun c => c = 0) := by
    refine ⟨g 11, [], rfl, ?_⟩
    rw [show (g 11).1 = (fun _ => False) from congrArg Prod.fst hlast]
    exact fun h => enabledNe_end h.symm
  rw [hsplit, changesOf_const_append _ _ _ hpre hex,
    show changesOf [g 11] = [g 11] from rfl,
    show (g 0).2 = 0 from obsTimeA_aU0_end, show g 11 = ((fun _ => False), 0) from hlast]


end Gabbro.Core.Ref
