module

public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.ExtraOkR3
public import Core.Trusted.Proofs.K3.M1.PBig.Big5.Guarantees

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  History lemmas over emitted runs at `p_big`: the marked list remembers the
  last requirement mark and nothing else (a crash clears it), the lock `0`
  state remembers the last acquisition until a release or a crash, and a
  cell's generation at one address remembers the allocations there. These
  are the run-global facts behind `PBigRunOkResid`.
-/

/-- A mark step appends its requirement to the marked list. -/
theorem marked_apply_mark {s : State} {c : Ctx} {p : Nat} :
    (Step.apply s (.mark c p)).marked = s.marked ++ [p] := rfl

/-- A crash clears the marked list. -/
theorem marked_apply_crash {s : State} :
    (Step.apply s .crash).marked = [] := rfl

/-- Any other step leaves the marked list unchanged. -/
theorem marked_apply_other {r : Step} {s : State}
    (hmark : ∀ c p, r ≠ .mark c p) (hcrash : r ≠ .crash) :
    (Step.apply s r).marked = s.marked := by
  cases r with
  | mark c p => exact absurd rfl (hmark c p)
  | crash => exact absurd rfl hcrash
  | _ => rfl

/-- The marked list at the end of a run: either the initial marks survive
    (no crash in the run), or a classified mark put the requirement there
    with no crash after it. -/
theorem marked_history : ∀ (rs : Run) (s0 : State),
    (∀ t, t < rs.length → ∀ c p, rs[t]? = some (.mark c p) → c = 0 ∧ p = 0) →
    0 ∈ (s0.after rs).marked →
    (0 ∈ s0.marked ∧ ∀ k, k < rs.length → rs[k]? ≠ some .crash) ∨
    (∃ t, t < rs.length ∧ rs[t]? = some (.mark 0 0) ∧
      ∀ k, t < k → k < rs.length → rs[k]? ≠ some .crash) := by
  intro rs
  induction rs with
  | nil =>
    intro s0 _ hmem
    exact Or.inl ⟨hmem, fun k hk => by simp only [List.length_nil] at hk; omega⟩
  | cons r rs ih =>
    intro s0 hclass hmem
    have hafter : s0.after (r :: rs) = (Step.apply s0 r).after rs := rfl
    rw [hafter] at hmem
    by_cases hcrash : r = .crash
    · subst hcrash
      have hclass' : ∀ t, t < rs.length → ∀ c p, rs[t]? = some (.mark c p) →
          c = 0 ∧ p = 0 := by
        intro t ht c p ht'
        exact hclass (t + 1) (by simp only [List.length_cons]; omega) c p (by
          simp only [List.getElem?_cons_succ]
          exact ht')
      rcases ih (Step.apply s0 .crash) hclass' hmem with ⟨hm0, -⟩ | ⟨t, htlen, htmark, htcrash⟩
      · rw [marked_apply_crash] at hm0
        cases hm0
      · exact Or.inr ⟨t + 1, by simp only [List.length_cons]; omega, by
          simp only [List.getElem?_cons_succ]
          exact htmark, by
          intro k hk1 hk2
          have hk' : rs[k - 1]? ≠ some .crash := by
            have hkk : k - 1 < rs.length := by
              have : k < rs.length + 1 := hk2
              omega
            exact htcrash (k - 1) (by omega) hkk
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          simp only [List.getElem?_cons_succ]
          exact hk'⟩
    · by_cases hmark : ∃ c p, r = .mark c p
      · obtain ⟨c, p, rfl⟩ := hmark
        have hcp : c = 0 ∧ p = 0 :=
          hclass 0 (by simp only [List.length_cons]; omega) c p
            (by simp only [List.getElem?_cons_zero])
        obtain ⟨rfl, rfl⟩ := hcp
        have hclass' : ∀ t, t < rs.length → ∀ c p, rs[t]? = some (.mark c p) →
            c = 0 ∧ p = 0 := by
          intro t ht c p ht'
          exact hclass (t + 1) (by simp only [List.length_cons]; omega) c p (by
            simp only [List.getElem?_cons_succ]
            exact ht')
        rw [marked_apply_mark] at hmem
        rcases ih (Step.apply s0 (.mark 0 0)) hclass' hmem with ⟨hm0, hnoc⟩ | ⟨t, htlen, htmark, htcrash⟩
        · exact Or.inr ⟨0, by simp only [List.length_cons]; omega, by simp only [List.getElem?_cons_zero], by
            intro k hk1 hk2
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            simp only [List.getElem?_cons_succ]
            exact hnoc k' (by simp only [List.length_cons] at hk2 ⊢; omega)⟩
        · exact Or.inr ⟨t + 1, by simp only [List.length_cons]; omega, by
            simp only [List.getElem?_cons_succ]
            exact htmark, by
            intro k hk1 hk2
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            simp only [List.getElem?_cons_succ]
            exact htcrash k' (by omega) (by simp only [List.length_cons] at hk2 ⊢; omega)⟩
      · have hmark' : ∀ c p, r ≠ .mark c p := by
          intro c p hcp
          exact hmark ⟨c, p, hcp⟩
        rw [marked_apply_other hmark' hcrash] at hmem
        have hclass' : ∀ t, t < rs.length → ∀ c p, rs[t]? = some (.mark c p) →
            c = 0 ∧ p = 0 := by
          intro t ht c p ht'
          exact hclass (t + 1) (by simp only [List.length_cons]; omega) c p (by
            simp only [List.getElem?_cons_succ]
            exact ht')
        rcases ih (Step.apply s0 r) hclass' hmem with ⟨hm0, hnoc⟩ | ⟨t, htlen, htmark, htcrash⟩
        · refine Or.inl ⟨hm0, ?_⟩
          intro k hk hkcrash
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero] at hkcrash
            exact hcrash hkcrash.symm
          | succ k' =>
            simp only [List.getElem?_cons_succ] at hkcrash
            exact hnoc k' (by simp only [List.length_cons] at hk ⊢; omega) hkcrash
        · exact Or.inr ⟨t + 1, by simp only [List.length_cons]; omega, by
            simp only [List.getElem?_cons_succ]
            exact htmark, by
            intro k hk1 hk2
            obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            simp only [List.getElem?_cons_succ]
            exact htcrash k' (by omega) (by simp only [List.length_cons] at hk2 ⊢; omega)⟩

/-- A release step of lock `0` by context `0` clears lock `0` in the
    successor state only if held by `0`. -/
theorem locks_apply_release {s : State} {c l : Nat} :
    (Step.apply s (.lockRelease c l)).locks =
      fun l' => if l' = l ∧ (s.locks l).map Prod.fst = some c then none else s.locks l' := rfl

/-- The lock `0` state at the end of a run: if it is free at the end and was
    held at the start, a classified release or a crash freed it. -/
theorem locks_history : ∀ (rs : Run) (s0 : State),
    (∀ t, t < rs.length → ∀ c l rk, rs[t]? = some (.lockAcquire c l rk) →
      c = 0 ∧ l = 0 ∧ rk = 0) →
    (∀ t, t < rs.length → ∀ c l, rs[t]? = some (.lockRelease c l) → c = 0 ∧ l = 0) →
    s0.locks 0 ≠ none →
    (s0.after rs).locks 0 = none →
    ∃ t, t < rs.length ∧ (rs[t]? = some (.lockRelease 0 0) ∨ rs[t]? = some .crash) := by
  intro rs
  induction rs with
  | nil =>
    intro s0 _ _ h0 hfin
    rw [show s0.after [] = s0 from rfl] at hfin
    exact absurd hfin h0
  | cons r rs ih =>
    intro s0 hacq hrel h0 hfin
    have hafter : s0.after (r :: rs) = (Step.apply s0 r).after rs := rfl
    rw [hafter] at hfin
    have hacq' : ∀ t, t < rs.length → ∀ c l rk, rs[t]? = some (.lockAcquire c l rk) →
        c = 0 ∧ l = 0 ∧ rk = 0 := by
      intro t ht c l rk ht'
      exact hacq (t + 1) (by simp only [List.length_cons]; omega) c l rk (by
        simp only [List.getElem?_cons_succ]
        exact ht')
    have hrel' : ∀ t, t < rs.length → ∀ c l, rs[t]? = some (.lockRelease c l) →
        c = 0 ∧ l = 0 := by
      intro t ht c l ht'
      exact hrel (t + 1) (by simp only [List.length_cons]; omega) c l (by
        simp only [List.getElem?_cons_succ]
        exact ht')
    by_cases hcrash : r = .crash
    · subst hcrash
      exact ⟨0, by simp only [List.length_cons]; omega, Or.inr (by simp only [List.getElem?_cons_zero])⟩
    · by_cases hrel0 : r = .lockRelease 0 0
      · subst hrel0
        exact ⟨0, by simp only [List.length_cons]; omega, Or.inl (by simp only [List.getElem?_cons_zero])⟩
      · have hne0 : (Step.apply s0 r).locks 0 ≠ none := by
          cases r with
          | lockAcquire c l rk =>
            have hcl : c = 0 ∧ l = 0 ∧ rk = 0 :=
              hacq 0 (by simp only [List.length_cons]; omega) c l rk
                (by simp only [List.getElem?_cons_zero])
            obtain ⟨rfl, rfl, rfl⟩ := hcl
            show (Step.apply s0 (.lockAcquire 0 0 0)).locks 0 ≠ none
            simp only [Step.apply, updAtSelf]
            intro hcontra
            cases hcontra
          | lockRelease c l =>
            have hcl : c = 0 ∧ l = 0 :=
              hrel 0 (by simp only [List.length_cons]; omega) c l
                (by simp only [List.getElem?_cons_zero])
            exact absurd (by rw [hcl.1, hcl.2]) hrel0
          | lockWait c l =>
            exact h0
          | crash => exact absurd rfl hcrash
          | _ => exact h0
        obtain ⟨t, htlen, ht⟩ := ih (Step.apply s0 r) hacq' hrel' hne0 hfin
        exact ⟨t + 1, by simp only [List.length_cons]; omega, by
          simp only [List.getElem?_cons_succ]
          exact ht⟩

end Gabbro.Core.Goal.M1
