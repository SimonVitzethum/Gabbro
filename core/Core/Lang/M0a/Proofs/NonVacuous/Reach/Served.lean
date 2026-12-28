module

public import Core.Trusted.Proofs.Code.FairRuns

/-
  Fair runs of any machine (`fair_exists`): of the duties that can be done the one done longest ago is done next, so a
  duty that can be done again and again is done again and again.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.Served

open Classical

/-- A number that never grows from some step on does not fall again and again. -/
theorem falls_no_more {f : Nat → Nat} {N : Nat} (h1 : ∀ m, N ≤ m → f (m + 1) ≤ f m)
    (h2 : ∀ n, ∃ m, n ≤ m ∧ f (m + 1) < f m) : False := by
  have down : ∀ k m, N ≤ m → f (m + k) ≤ f m := by
    intro k
    induction k with
    | zero => exact fun _ _ => Nat.le_refl _
    | succ k ih => exact fun m hm => Nat.le_trans (h1 (m + k) (Nat.le_add_right_of_le hm)) (ih m hm)
  have : ∀ v n, N ≤ n → f n ≤ v → False := by
    intro v
    induction v with
    | zero =>
      intro n hn h
      obtain ⟨m, h3, h4⟩ := h2 n
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h3
      have := down k n hn
      omega
    | succ v ih =>
      intro n hn h
      obtain ⟨m, h3, h4⟩ := h2 n
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h3
      have := down k n hn
      exact ih (n + k + 1) (by omega) (by omega)
  exact this _ N (Nat.le_refl _) (Nat.le_refl _)

section
variable {S L O : Type} (num : O → Nat) (step : S → L → S → Prop) (serves : L → O → Prop) (quiet : L → Prop)

/-- The duty can be done in the state. -/
def Due (s : S) (o : O) : Prop := ∃ l t, step s l t ∧ serves l o

/-- The rank of a duty: when it was done last, and then its number. -/
def rank (last : O → Nat) (o : O) : Nat := Nat.pair (last o) (num o)

/-- Step `n` of the schedule: a duty of least rank, if one can be done, and else a quiet step. -/
def Next (n : Nat) (u : S × (O → Nat)) (l : L) (v : S × (O → Nat)) : Prop :=
  step u.1 l v.1 ∧
    ((∃ o, serves l o ∧ v.2 = (fun o' => if o' = o then n + 1 else u.2 o') ∧
      ∀ o', Due step serves u.1 o' → rank num u.2 o ≤ rank num u.2 o') ∨
    (quiet l ∧ v.2 = u.2 ∧ ∀ o, ¬ Due step serves u.1 o))

variable {num step serves quiet}

theorem next_exists (idle : ∀ s, ∃ l t, step s l t ∧ quiet l) (n : Nat) (u : S × (O → Nat)) :
    ∃ l v, Next num step serves quiet n u l v := by
  by_cases h : ∃ v o, Due step serves u.1 o ∧ rank num u.2 o = v
  · obtain ⟨o, ⟨l, t, h1, h2⟩, h3⟩ := Nat.find_spec h
    exact ⟨l, ⟨t, _⟩, h1, .inl ⟨o, h2, rfl, fun o' h4 => h3 ▸ Nat.find_min' h ⟨o', h4, rfl⟩⟩⟩
  · obtain ⟨l, t, h1, h2⟩ := idle u.1
    exact ⟨l, ⟨t, u.2⟩, h1, .inr ⟨h2, rfl, fun o h3 => h ⟨_, o, h3, rfl⟩⟩⟩

/-- The ranks below `K`. -/
noncomputable def low (num : O → Nat) (K : Nat) (last : O → Nat) : Finset Nat :=
  (Finset.range K).filter fun v => ∃ o, rank num last o = v

variable {n K : Nat} {u v : S × (O → Nat)} {l : L}

theorem low_sub (h : Next num step serves quiet n u l v) (hK : K ≤ n) : low num K v.2 ⊆ low num K u.2 := by
  intro w hw
  rw [low, Finset.mem_filter] at hw ⊢
  obtain ⟨h1, o', h2⟩ := hw
  refine ⟨h1, o', ?_⟩
  have h1 := Finset.mem_range.mp h1
  rcases h.2 with ⟨o, -, h3, -⟩ | ⟨-, h3, -⟩
  · rw [h3] at h2
    unfold rank at h2 ⊢
    dsimp only at h2
    by_cases ho : o' = o
    · rw [if_pos ho] at h2
      have := Nat.left_le_pair (n + 1) (num o')
      omega
    · rwa [if_neg ho] at h2
  · rwa [h3] at h2

/-- Where a duty of rank `K` can be done and another is done, that one had a lower rank and has it no more. -/
theorem low_lost (hnum : ∀ o o', num o = num o' → o = o') (h : Next num step serves quiet n u l v) (hK : K ≤ n) {o : O}
    (ho : rank num u.2 o = K) (hd : Due step serves u.1 o) (hn : ¬ serves l o) :
    (low num K v.2).card < (low num K u.2).card := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (low_sub h hK)).mpr ?_)
  rcases h.2 with ⟨o₁, h1, h2, h3⟩ | ⟨-, -, h3⟩
  · have hne : rank num u.2 o₁ ≠ K := fun h4 => by
      rw [← ho] at h4
      cases hnum _ _ (Nat.pair_eq_pair.mp h4).2
      exact hn h1
    have hlt := Nat.lt_of_le_of_ne (ho ▸ h3 o hd) hne
    refine ⟨rank num u.2 o₁, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, o₁, rfl⟩, fun h4 => ?_⟩
    obtain ⟨-, o₂, h5⟩ := Finset.mem_filter.mp h4
    rw [h2] at h5
    have h6 := hnum _ _ (Nat.pair_eq_pair.mp h5).2
    have h7 := (Nat.pair_eq_pair.mp h5).1
    dsimp only at h7
    rw [if_pos h6] at h7
    have := Nat.left_le_pair (u.2 o₁) (num o₁)
    unfold rank at hlt
    omega
  · exact absurd hd (h3 o)

/-- **Fair runs of any machine that has a quiet step in every state.** -/
theorem fair_exists (hnum : ∀ o o', num o = num o' → o = o') (idle : ∀ s, ∃ l t, step s l t ∧ quiet l) (s : S) :
    ∃ (st : Nat → S) (lb : Nat → L), st 0 = s ∧ (∀ n, step (st n) (lb n) (st (n + 1))) ∧
      (∀ n, quiet (lb n) ∨ ∃ o, serves (lb n) o) ∧
      ∀ o, (∀ n, ∃ m, n ≤ m ∧ Due step serves (st m) o) → ∀ n, ∃ m, n ≤ m ∧ serves (lb m) o := by
  have hs : ∀ n u, ∃ v l, Next num step serves quiet n u l v := fun n u => by
    obtain ⟨l, v, h⟩ := next_exists (num := num) (serves := serves) idle n u
    exact ⟨v, l, h⟩
  let go : Nat → S × (O → Nat) := fun n => Nat.rec (s, fun _ => 0) (fun n u => (hs n u).choose) n
  let lb : Nat → L := fun n => (hs n (go n)).choose_spec.choose
  have h : ∀ n, Next num step serves quiet n (go n) (lb n) (go (n + 1)) := fun n =>
    (hs n (go n)).choose_spec.choose_spec
  refine ⟨fun n => (go n).1, lb, rfl, fun n => (h n).1, fun n => ?_, fun o ho n => ?_⟩
  · exact (h n).2.elim (fun ⟨o, h1, _⟩ => .inr ⟨o, h1⟩) fun h1 => .inl h1.1
  · refine Classical.byContradiction fun hn => ?_
    have never : ∀ m, n ≤ m → ¬ serves (lb m) o := fun m hm h1 => hn ⟨m, hm, h1⟩
    have same : ∀ k, (go (n + k)).2 o = (go n).2 o := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [← ih]
        rcases (h (n + k)).2 with ⟨o₁, h1, h2, -⟩ | ⟨-, h2, -⟩
        · refine (congrFun h2 o).trans (if_neg fun he => ?_)
          exact never _ (Nat.le_add_right _ _) (he ▸ h1)
        · exact congrFun h2 o
    have hr : ∀ m, n ≤ m → rank num (go m).2 o = rank num (go n).2 o := fun m hm => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      unfold rank
      rw [same k]
    refine falls_no_more (f := fun m => (low num (rank num (go n).2 o) (go m).2).card)
      (N := max n (rank num (go n).2 o)) (fun m hm => ?_) fun k => ?_
    · exact Finset.card_le_card (low_sub (h m) (Nat.le_trans (Nat.le_max_right _ _) hm))
    · obtain ⟨m, h1, h2⟩ := ho (max k (max n (rank num (go n).2 o)))
      have h3 := Nat.le_trans (Nat.le_max_right _ _) h1
      have h4 := Nat.le_trans (Nat.le_max_left _ _) h3
      exact ⟨m, Nat.le_trans (Nat.le_max_left _ _) h1, low_lost hnum (h m)
        (Nat.le_trans (Nat.le_max_right _ _) h3) (hr m h4) h2 (never m h4)⟩

end

end Gabbro.Core.Lang.M0a.Served
