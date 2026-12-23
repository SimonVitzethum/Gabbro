module

public import Core.Trusted.Proofs.Runs.Flow.Same.Lockstep

/-
  The last event of a context is determined by what lies before it and by the choices of the environment it shows
  (`ThreadSteps.determined`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x y : Execution} {code : Code} {hw : Hw} {c : Ctx} {n : Nat}

/-- Up to the next event that is no answer and starts nothing again, two threads from one stage come to one stage. -/
theorem ThreadSteps.meet {s : ThreadStage} {as rest rest' : List (Nat × Ev)} {j : Nat} {h h' : Ev}
    (hh : ¬ h.isAnswer) (hh' : ¬ h'.isAnswer) (hr : ¬ h.isRestart c) (hr' : ¬ h'.isRestart c) (hA : h.acts = h'.acts)
    (ha : ∀ p ∈ as, p.2.isAnswer) (hR : ∀ p ∈ as, Into x y c p.1) (R : Into x y c j) (hfr : (x.free j).isSome = true)
    (H : ThreadSteps x code hw c s (as ++ (j, h) :: rest)) (H' : ThreadSteps y code hw c s (as ++ (j, h') :: rest')) :
    ∃ s₀ s₁ s₂, ThreadGo x code hw c j s₀ h s₁ ∧ ThreadGo y code hw c j s₀ h' s₂ ∧
      ThreadSteps x code hw c s₁ rest ∧ ThreadSteps y code hw c s₂ rest' := by
  rcases H.strip hh ha with ⟨s₁, h1, h2⟩ | ⟨t, t₁, a₁, a₂, s₁, rfl, h1, h2, h3, h4, h5⟩ <;>
    rcases H'.strip hh' ha with ⟨s₂, h1', h2'⟩ | ⟨u, u₁, b₁, b₂, s₂, hu, h1', h2', h3', h4', h5'⟩
  · exact ⟨s, s₁, s₂, h1, h1', h2, h2'⟩
  · subst hu
    obtain ⟨d, rd, rfl⟩ := h2'.tick hh' hr' h4'
    have := h2'.clash h1
    rw [hA] at this
    cases this
  · obtain ⟨d, rd, rfl⟩ := h2.tick hh hr h4
    have := h2.clash h1'
    rw [← hA] at this
    cases this
  · cases hu
    obtain ⟨d, rd, rfl⟩ := h2.tick hh hr h4
    obtain ⟨d', rd', rfl⟩ := h2'.tick hh' hr' h4'
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hfr
    have ha₂ : ∀ p ∈ a₂, ∃ c' m, p.2 = .recv c' m := fun p hp => ha p (h1 ▸ List.mem_append_right _ hp)
    have hb₂ : ∀ p ∈ b₂, ∃ c' m, p.2 = .recv c' m := fun p hp => ha p (h1' ▸ List.mem_append_right _ hp)
    have hl := (h3 a₂ j _ _ _ _ f rfl ha₂ hf).symm.trans
      (h3' b₂ j _ _ _ _ f rfl hb₂ ((R.free j (Nat.le_refl j)).trans hf))
    obtain ⟨rfl, rfl⟩ := List.append_inj' (h1.symm.trans h1') hl
    have : t₁ = u₁ := by
      cases a₂ with
      | nil => exact ThreadRan.determined R h2 h2'
      | cons p a₂ => exact ThreadRan.determined (hR p (h1 ▸ List.mem_append_right _ List.mem_cons_self)) h2 h2'
    subst this
    exact ⟨_, s₁, s₂, h4, h4', h5, h5'⟩

/-- The control an event that starts the context again leaves it at: its entry after a partial reset, the recorded one
    after a crash. -/
def Ev.restarted (code : Code) (c : Ctx) (f : Free) : Ev → TCtl
  | .resetDev _ => TCtl.init code c
  | _ => f.ctl c

/-- An event that starts the context again leaves it where the execution records. -/
theorem ThreadSteps.restart {s : ThreadStage} {as rest : List (Nat × Ev)} {j : Nat} {h : Ev} {f : Free}
    (hf : x.free j = some f) (hr : h.isRestart c) (ha : ∀ p ∈ as, p.2.isAnswer)
    (H : ThreadSteps x code hw c s (as ++ (j, h) :: rest)) :
    ThreadSteps x code hw c (.run (h.restarted code c f)) rest := by
  have key : ∀ s s', ThreadGo x code hw c j s h s' →
      s' = .run (h.restarted code c f) := by
    intro s s' hg
    rcases hr with rfl | rfl | rfl
    · cases hg with
      | crash _ _ h1 => rw [h1.2 f hf]; rfl
      | emit _ _ _ _ _ _ _ h => cases h
    · cases hg with
      | crashWarm _ _ h1 => rw [h1.2 f hf]; rfl
      | emit _ _ _ _ _ _ _ h => cases h
    · cases hg with
      | resetDev => rfl
      | emit _ _ _ _ _ _ _ h => cases h
  have hh : ¬ h.isAnswer := by
    rintro ⟨_, _, rfl⟩
    rcases hr with h | h | h <;> cases h
  rcases H.strip hh ha with ⟨s', h1, h2⟩ | ⟨_, _, _, _, s', -, -, -, -, h1, h2⟩
  · rw [← key _ _ h1]; exact h2
  · rw [← key _ _ h1]; exact h2

/-- A list of events begins with answers, up to its end or its first event that is none. -/
theorem answers_split (l : List (Nat × Ev)) : (∀ p ∈ l, p.2.isAnswer) ∨
    ∃ as j h rest, l = as ++ (j, h) :: rest ∧ (∀ p ∈ as, p.2.isAnswer) ∧ ¬ h.isAnswer := by
  induction l with
  | nil => exact Or.inl fun p hp => nomatch hp
  | cons p l ih =>
    by_cases hp : p.2.isAnswer
    · rcases ih with h | ⟨as, j, h, rest, rfl, h1, h2⟩
      · exact Or.inl fun q hq => (List.mem_cons.mp hq).elim (fun h => h ▸ hp) (h q)
      · exact Or.inr ⟨p :: as, j, h, rest, rfl, fun q hq => (List.mem_cons.mp hq).elim (fun h => h ▸ hp) (h1 q), h2⟩
    · exact Or.inr ⟨[], p.1, p.2, l, rfl, fun _ hq => (List.not_mem_nil hq).elim, hp⟩

/-- The last event of a context in two executions that are the same below it is the same, where the two events show the
    same choices of the environment. -/
theorem ThreadSteps.determined (R : Into x y c n) (hst : hw.stableHw = true)
    (hfr : ∀ k, k ≤ n → (x.free k).isSome = true) {e e' : Ev} (he : x.event n = some e) (he' : y.event n = some e')
    (hn : ¬ e.isAnswer) (hn' : ¬ e'.isAnswer) (hr : ¬ e.isRestart c) (hr' : ¬ e'.isRestart c) (A : Ev.Alike c e e') :
    ∀ (m : Nat) (pre : List (Nat × Ev)) (s : ThreadStage), pre.length ≤ m →
      (∀ p ∈ pre, p.1 < n ∧ x.event p.1 = some p.2 ∧ ((p.2.ctx = c ∧ p.2.ofHw = false) ∨ p.2 = .crash ∨
        p.2 = .crashWarm)) →
      ThreadSteps x code hw c s (pre ++ [(n, e)]) → ThreadSteps y code hw c s (pre ++ [(n, e')]) → e = e' := by
  have into : ∀ p : Nat × Ev, p.1 < n → x.event p.1 = some p.2 → p.2.ctx = c → p.2.ofHw = false → Into x y c p.1 :=
    fun p h1 h2 h3 h4 => h3 ▸ R.prior h1 h2 h4
  have ans : ∀ p : Nat × Ev, ((p.2.ctx = c ∧ p.2.ofHw = false) ∨ p.2 = .crash ∨ p.2 = .crashWarm) → p.2.isAnswer →
      p.2.ctx = c ∧ p.2.ofHw = false := by
    rintro ⟨k, _⟩ h ⟨_, _, rfl⟩
    rcases h with h | h | h
    · exact h
    · cases h
    · cases h
  intro m
  induction m with
  | zero =>
    intro pre s hl hp H H'
    cases List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    obtain ⟨s₀, s₁, s₂, h1, h2, -, -⟩ := ThreadSteps.meet (as := []) hn hn' hr hr' A.acts (fun p hp => nomatch hp)
      (fun p hp => nomatch hp) R (hfr n (Nat.le_refl n)) H H'
    exact (h1.determined R hst (hfr n (Nat.le_refl n)) he he' A h2).1
  | succ m ih =>
    intro pre s hl hp H H'
    rcases answers_split pre with ha | ⟨as, j, h, rest, rfl, ha, hh⟩
    · obtain ⟨s₀, s₁, s₂, h1, h2, -, -⟩ := ThreadSteps.meet hn hn' hr hr' A.acts ha
        (fun p hq => into p (hp p hq).1 (hp p hq).2.1 (ans p (hp p hq).2.2 (ha p hq)).1
          (ans p (hp p hq).2.2 (ha p hq)).2) R (hfr n (Nat.le_refl n)) H H'
      exact (h1.determined R hst (hfr n (Nat.le_refl n)) he he' A h2).1
    · rw [List.append_assoc, List.cons_append] at H H'
      have hj := hp (j, h) (List.mem_append_right _ List.mem_cons_self)
      have hrest : ∀ p ∈ rest, p ∈ as ++ (j, h) :: rest := fun p hq =>
        List.mem_append_right _ (List.mem_cons_of_mem _ hq)
      have has : ∀ p ∈ as, p ∈ as ++ (j, h) :: rest := fun p hq => List.mem_append_left _ hq
      have hlen : rest.length ≤ m := by
        rw [List.length_append, List.length_cons] at hl
        exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_add_left _ _) hl)
      have hfj := hfr j (Nat.le_of_lt hj.1)
      by_cases hres : h.isRestart c
      · obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hfj
        exact ih rest _ hlen (fun p hq => hp p (hrest p hq)) (H.restart hf hres ha)
          (H'.restart ((R.free j (Nat.le_of_lt hj.1)).trans hf) hres ha)
      · have hjo : h.ctx = c ∧ h.ofHw = false := by
          rcases hj.2.2 with h1 | h1 | h1
          · exact h1
          · exact (hres (Or.inl h1)).elim
          · exact (hres (Or.inr (Or.inl h1))).elim
        have Rj := into (j, h) hj.1 hj.2.1 hjo.1 hjo.2
        obtain ⟨s₀, s₁, s₂, h1, h2, h3, h4⟩ := ThreadSteps.meet hh hh hres hres rfl ha
          (fun p hq => into p (hp p (has p hq)).1 (hp p (has p hq)).2.1 (ans p (hp p (has p hq)).2.2 (ha p hq)).1
            (ans p (hp p (has p hq)).2.2 (ha p hq)).2) Rj hfj H H'
        obtain ⟨-, rfl⟩ := h1.determined Rj hst hfj hj.2.1 (R.old hj.1 hj.2.1) .rfl h2
        exact ih rest _ hlen (fun p hq => hp p (hrest p hq)) h3 h4

end Gabbro.Core.Axiomatic
