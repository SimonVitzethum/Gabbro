module

public import Core.Trusted.Proofs.Runs.Flow.Unrevealed

/-
  Noninterference where nothing is secret: an execution whose answers and cells all have the label zero, with no party
  of a clearance above zero, is its own secret-free execution (`secretsZero_of_labels`), so the legs of secrecy hold of
  it whatever is observed (`NoninterferentAt.same` over B, `CodeModel.secureAFrom_same` over A).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {outside conf : Ctx → Bool} {clearance : Ctx → Nat} {ℓ : Nat}

/-- Among the numbers below `n` with a property there is a greatest. -/
theorem exists_greatest {P : Nat → Prop} : ∀ n, (∃ a, a < n ∧ P a) →
    ∃ a, a < n ∧ P a ∧ ∀ b, b < n → P b → b ≤ a
  | 0, ⟨_, h, _⟩ => (Nat.not_lt_zero _ h).elim
  | n + 1, ⟨a, h, hp⟩ => by
    by_cases hn : P n
    · exact ⟨n, Nat.lt_succ_self n, hn, fun b hb _ => Nat.le_of_lt_succ hb⟩
    · have low : ∀ b, b < n + 1 → P b → b < n := fun b hb hq =>
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hb) fun he => hn (he ▸ hq)
      obtain ⟨m, h1, h2, h3⟩ := exists_greatest n ⟨a, low a h hp, hp⟩
      exact ⟨m, Nat.lt_succ_of_lt h1, h2, fun b hb hq => h3 b (low b hb hq) hq⟩

/-- No location is in a cell above any level where every cell is created with the label zero. -/
theorem not_locAbove (hl : ∀ a base size gen owner label kind purpose,
    x.Created a base size gen owner label kind purpose → label = 0) (i l : Nat) : ¬ x.LocAbove i l ℓ := by
  intro h
  let P : Nat → Prop := fun a => ∃ base size gen owner lb kind purpose,
    x.Created a base size gen owner lb kind purpose ∧ base ≤ l ∧ l < base + size ∧ ¬ x.CrashBetween a i ∧
      ∀ f, x.Ends f base gen → ¬ (a < f ∧ f < i)
  have h0 : Flows 0 ℓ := Nat.zero_and _
  by_cases hP : ∃ a, a < i ∧ P a
  · obtain ⟨a, h1, ⟨base, size, gen, owner, lb, kind, purpose, h2, h3, h4, h5, h6⟩, h7⟩ := exists_greatest i hP
    cases hl _ _ _ _ _ _ _ _ h2
    refine h 0 (Or.inl ⟨a, base, size, gen, owner, kind, purpose, h2, h3, h4, h1, h5, h6, ?_⟩) h0
    exact fun a' b' s' g' o' l' k' p' k1 k2 k3 k4 k5 k6 => h7 a' k4 ⟨b', s', g', o', l', k', p', k1, k2, k3, k5, k6⟩
  · refine h 0 (Or.inr ⟨?_, rfl⟩) h0
    exact fun a b' s' g' o' l' k' p' k1 k2 k3 k4 k5 k6 => hP ⟨a, k4, b', s', g', o', l', k', p', k1, k2, k3, k5, k6⟩

/-- An execution whose answers and cells have the label zero holds no secret, where no party is cleared above zero. -/
theorem secretsZero_of_labels (hc : ∀ c, clearance c = 0)
    (hr : ∀ i c m, x.event i = some (.recv c m) → m.label = 0)
    (hl : ∀ a base size gen owner label kind purpose,
      x.Created a base size gen owner label kind purpose → label = 0) : x.SecretsZero outside clearance ℓ := by
  have h0 : ∀ {n : Nat}, n = 0 → Flows n ℓ := fun h => by rw [h]; exact Nat.zero_and _
  refine ⟨fun i c m h hf => (hf (h0 (hr i c m h))).elim, fun i h e a d _ _ _ hf => (not_locAbove hl i _ hf).elim,
    ?_, ?_, ?_, ?_⟩
  all_goals intros; exact absurd (h0 (hc _)) ‹_›

theorem AnswersByHistory.refl {α β : Type} (h : List (α × β)) : AnswersByHistory h h := by
  intro l l' r r' a b h1 h2 h3
  have h4 : l.length = l'.length := by
    have h5 := congrArg List.length h3
    simp only [List.length_map, List.length_append, List.length_cons, List.length_nil] at h5
    omega
  have h6 := (List.append_inj (h1.symm.trans h2) h4).2
  cases h6
  rfl

theorem Execution.SameAllocatorChoices.refl (x : Execution) : x.SameAllocatorChoices x :=
  ⟨AnswersByHistory.refl _, AnswersByHistory.refl _, AnswersByHistory.refl _⟩

/-- Executions that hold no secret are noninterferent at every level: each is its own secret-free match. -/
theorem NoninterferentAt.same {E : Execution → Prop} {hw : Hw} {release : Ctx → Nat → Bool} {chan level : Nat → Nat}
    {isolated shared : Nat → Bool} {wall : List (Ctx × Nat) → Nat}
    (hz : ∀ x, E x → x.SecretsZero outside clearance ℓ) :
    NoninterferentAt E E hw outside conf clearance release chan level isolated shared wall ℓ :=
  fun x hx => ⟨x, hx, hz x hx, .refl x, rfl, rfl, rfl, rfl, rfl,
    fun z h1 h2 => ⟨z, h1, h2, hz z h1, .refl z, rfl, rfl, rfl, rfl, rfl⟩,
    fun z h1 h2 _ => ⟨z, h1, h2, .refl z, rfl, rfl, rfl, rfl, rfl⟩⟩

end Gabbro.Core.Axiomatic

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref Gabbro.Core.Axiomatic

/-- Runs of A that hold no secret are noninterferent at every level, where nothing is revealed. -/
theorem CodeModel.secureAFrom_same (M : CodeModel) {p : String} {h : Hw} {ℓ : Nat} {u0 : CSys} {s : State}
    (hr : ∀ c, h.reveals c = 0) (hz : ∀ tr, Trace (M.step p h) u0 tr →
      (M.readOfFrom p s u0.uarch tr).SecretsZero (M.decl p).outside (M.decl p).clearance ℓ) :
    M.SecureAFrom p h ℓ u0 s := by
  intro tr ht
  rw [step_simulated_eq hr]
  exact ⟨tr, ht, hz tr ht, .refl _, rfl, rfl, rfl, rfl, enabledChanges_simulated,
    fun z h1 h2 => ⟨z, h1, h2, hz z h1, .refl _, rfl, rfl, rfl, rfl, enabledChanges_simulated⟩,
    fun z h1 h2 _ => ⟨z, h1, h2, .refl _, rfl, rfl, rfl, rfl, enabledChanges_simulated⟩⟩

end Gabbro.Core.Goal
