module

public import Core.Trusted.Proofs.Code.FairExists

/-
  The scheduled run is fair, so fair runs exist from every state (`fairRun_exists`). See `FairExists` for
  the scheduler and the idea of the proof.
-/

@[expose] public section

namespace Gabbro.Core.Ref

open Classical

/-- A context that does not act from step `N` on keeps the time it was last served. -/
theorem fairSched_last_stays (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (c : Ctx) (N : Nat)
    (hno : ∀ m, N ≤ m → ¬ ActsAt (fairLabel code decl hw u₀) m c) :
    ∀ j, (fairSched code decl hw u₀ (N + j)).2 c = (fairSched code decl hw u₀ N).2 c := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    have step : (fairSched code decl hw u₀ (N + j + 1)).2 c = (fairSched code decl hw u₀ (N + j)).2 c := by
      rcases fairSched_last_step code decl hw u₀ (N + j) with ⟨c', r, v, _, _, _, _, hl, hlast, _⟩ | ⟨_, hlast⟩
      · rw [hlast]
        have hc : c ≠ c' := by
          intro h
          subst h
          exact hno (N + j) (Nat.le_add_right N j) ⟨r, v, _, _, _, _, hl⟩
        exact fairSched_upd_other _ _ hc
      · rw [hlast]
    exact step.trans ih

/-- The priorities below `K` at step `m`. -/
noncomputable def fairLow (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (K m : Nat) : Finset Nat :=
  (Finset.range K).filter fun k => ∃ c', Nat.pair ((fairSched code decl hw u₀ m).2 c') c' = k

/-- After step `K` the priorities below `K` only disappear: a served context gets a priority above `K`. -/
theorem fairLow_sub (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (K m : Nat) (hm : K ≤ m) :
    fairLow code decl hw u₀ K (m + 1) ⊆ fairLow code decl hw u₀ K m := by
  intro k hk
  rw [fairLow, Finset.mem_filter] at hk ⊢
  obtain ⟨hkK, c', hc'⟩ := hk
  have hk' := Finset.mem_range.mp hkK
  refine ⟨hkK, ?_⟩
  rcases fairSched_last_step code decl hw u₀ m with ⟨cs, r, v, _, _, _, _, _, hlast, _⟩ | ⟨_, hlast⟩
  · by_cases h : c' = cs
    · exfalso
      rw [hlast, h, fairSched_upd_self] at hc'
      have h1 := Nat.left_le_pair (m + 1) cs
      omega
    · rw [hlast, fairSched_upd_other _ _ h] at hc'
      exact ⟨c', hc'⟩
  · rw [hlast] at hc'
    exact ⟨c', hc'⟩

/-- When `c` (of priority `K`) is enabled after step `K` but does not act, the served context's priority
    leaves the set of priorities below `K`. -/
theorem fairLow_lost (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (K m : Nat) (c : Ctx) (hm : K ≤ m)
    (hK : Nat.pair ((fairSched code decl hw u₀ m).2 c) c = K)
    (hen : Enabled code decl hw (fairSched code decl hw u₀ m).1 c)
    (hno : ¬ ActsAt (fairLabel code decl hw u₀) m c) :
    fairLow code decl hw u₀ K (m + 1) ⊂ fairLow code decl hw u₀ K m := by
  rw [Finset.ssubset_iff_of_subset (fairLow_sub code decl hw u₀ K m hm)]
  rcases fairSched_last_step code decl hw u₀ m with ⟨cs, r, v, _, _, _, _, hl, hlast, hmin⟩ | ⟨hnot, _⟩
  · have hne : c ≠ cs := by
      intro h
      subst h
      exact hno ⟨r, v, _, _, _, _, hl⟩
    have hle := hmin c hen
    have hneK : Nat.pair ((fairSched code decl hw u₀ m).2 cs) cs ≠ K := by
      intro h
      rw [← hK] at h
      exact hne (Nat.pair_eq_pair.mp h).2.symm
    refine ⟨Nat.pair ((fairSched code decl hw u₀ m).2 cs) cs, ?_, ?_⟩
    · rw [fairLow, Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (by omega), cs, rfl⟩
    · intro hin
      rw [fairLow, Finset.mem_filter] at hin
      obtain ⟨hr, c'', hc''⟩ := hin
      have hr' := Finset.mem_range.mp hr
      by_cases h : c'' = cs
      · rw [hlast, h, fairSched_upd_self] at hc''
        have h1 := Nat.left_le_pair (m + 1) cs
        omega
      · rw [hlast, fairSched_upd_other _ _ h] at hc''
        exact h (Nat.pair_eq_pair.mp hc'').2
  · exact absurd hen (hnot c)

theorem fairLow_anti (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (K a : Nat) (ha : K ≤ a) :
    ∀ j, (fairLow code decl hw u₀ K (a + j)).card ≤ (fairLow code decl hw u₀ K a).card := by
  intro j
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    exact Nat.le_trans (Finset.card_le_card (fairLow_sub code decl hw u₀ K (a + j) (by omega))) ih

/-- The scheduled run is fair. -/
theorem fairSched_fair (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) :
    FairRun code decl hw (fun n => (fairSched code decl hw u₀ n).1) (fairLabel code decl hw u₀) := by
  intro c hinf N0
  apply Classical.byContradiction
  intro hnot
  have hno : ∀ m, N0 ≤ m → ¬ ActsAt (fairLabel code decl hw u₀) m c := fun m hm ha => hnot ⟨m, hm, ha⟩
  have hstay := fairSched_last_stays code decl hw u₀ c N0 hno
  obtain ⟨K, hK⟩ : ∃ K, Nat.pair ((fairSched code decl hw u₀ N0).2 c) c = K := ⟨_, rfl⟩
  have hKm : ∀ m, N0 + K ≤ m → Nat.pair ((fairSched code decl hw u₀ m).2 c) c = K := by
    intro m hm
    have h := hstay (m - N0)
    rw [Nat.add_sub_cancel' (by omega)] at h
    rw [h]
    exact hK
  have hdec : ∀ j, ∃ m, N0 + K ≤ m ∧
      (fairLow code decl hw u₀ K m).card + j ≤ (fairLow code decl hw u₀ K (N0 + K)).card := by
    intro j
    induction j with
    | zero => exact ⟨N0 + K, Nat.le_refl _, Nat.le_refl _⟩
    | succ j ih =>
      obtain ⟨m, hm, hj⟩ := ih
      obtain ⟨m', hm', hen⟩ := hinf m
      have hlt := Finset.card_lt_card
        (fairLow_lost code decl hw u₀ K m' c (by omega) (hKm m' (by omega)) hen (hno m' (by omega)))
      have hle := fairLow_anti code decl hw u₀ K m (by omega) (m' - m)
      rw [Nat.add_sub_cancel' hm'] at hle
      exact ⟨m' + 1, by omega, by omega⟩
  obtain ⟨m, _, hm⟩ := hdec ((fairLow code decl hw u₀ K (N0 + K)).card + 1)
  omega

/-- From every state of machine A there is an infinite run on which hardware and host are fair, and on which
    the outside never acts. -/
theorem fairRun_exists (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) :
    ∃ state label, IsInfRun code decl hw u₀ state label ∧ FairRun code decl hw state label ∧
      ∀ n, label n = none ∨ ∃ c r v d cell w rd, label n = some (.act c r v d cell w rd) :=
  ⟨fun n => (fairSched code decl hw u₀ n).1, fairLabel code decl hw u₀,
    ⟨rfl, fun n => (fairSched_ok code decl hw u₀ n).1⟩, fairSched_fair code decl hw u₀,
    fairLabel_kind code decl hw u₀⟩

end Gabbro.Core.Ref
