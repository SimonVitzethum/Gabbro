module

public import Core.Trusted.Runs.Fair
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Finset.Card

/-
  Fair runs exist: from every state of machine A there is an infinite run on which hardware and host are
  fair, so the progress leg of the goal is never vacuous. The scheduler serves, among the enabled
  contexts, the one served longest ago (ties by number: the priority is the pair of the time it was last
  served and its number); when no context is enabled the run waits.
  Suppose a context `c` is enabled again and again but from step `N` on never acts. Its priority stays `K`.
  Every context served after step `K` gets a priority above `K` and keeps it, so from then on the set of
  priorities below `K` only shrinks; and whenever `c` is enabled, the context served instead has a priority
  below `K` and leaves the set. A finite set cannot shrink forever.
-/

@[expose] public section

namespace Gabbro.Core.Ref

open Classical

theorem fairSched_upd_self {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : upd f a b a = b := by
  unfold upd
  exact if_pos rfl

theorem fairSched_upd_other {α β : Type} [DecidableEq α] (f : α → β) {a x : α} (b : β) (h : x ≠ a) :
    upd f a b x = f x := by
  unfold upd
  exact if_neg h

/-- What the scheduler may do at step `n` from `q` (a state and the time every context was last served): a
    step of the run; when some context is enabled it serves an enabled context of least priority and marks it
    served at `n + 1`; otherwise nothing happens. The priority of `c` is `Nat.pair (last c) c`: served
    earlier first, then the lower number. -/
def FairSchedOk (code : Code) (decl : Decl) (hw : Hw) (n : Nat) (q : CSys × (Ctx → Nat))
    (out : Option CEv × CSys × (Ctx → Nat)) : Prop :=
  CStepOrWait code decl hw q.1 out.1 out.2.1 ∧
  ((∃ c, Enabled code decl hw q.1 c) →
    ∃ c r v d cell w rd, out.1 = some (.act c r v d cell w rd) ∧ out.2.2 = upd q.2 c (n + 1) ∧
      ∀ c', Enabled code decl hw q.1 c' → Nat.pair (q.2 c) c ≤ Nat.pair (q.2 c') c') ∧
  ((¬ ∃ c, Enabled code decl hw q.1 c) → out.1 = none ∧ out.2.2 = q.2)

theorem fairSchedOk_exists (code : Code) (decl : Decl) (hw : Hw) (n : Nat) (q : CSys × (Ctx → Nat)) :
    ∃ out, FairSchedOk code decl hw n q out := by
  by_cases hen : ∃ c, Enabled code decl hw q.1 c
  · have hk : ∃ k, ∃ c, Enabled code decl hw q.1 c ∧ Nat.pair (q.2 c) c = k := by
      obtain ⟨c, hc⟩ := hen
      exact ⟨_, c, hc, rfl⟩
    obtain ⟨c, hc, hck⟩ := Nat.find_spec hk
    obtain ⟨r, v, d, cell, w, rd, t, hs⟩ := hc
    refine ⟨(some (.act c r v d cell w rd), t, upd q.2 c (n + 1)), Or.inl hs,
      fun _ => ⟨c, r, v, d, cell, w, rd, rfl, rfl, fun c' hc' => ?_⟩, fun h => absurd hen h⟩
    rw [hck]
    exact Nat.find_min' hk ⟨c', hc', rfl⟩
  · exact ⟨(none, q.1, q.2), Or.inr ⟨rfl, rfl⟩, fun h => absurd h hen, fun _ => ⟨rfl, rfl⟩⟩

/-- The scheduler's choice at step `n` from `q`. -/
noncomputable def fairSchedOut (code : Code) (decl : Decl) (hw : Hw) (n : Nat) (q : CSys × (Ctx → Nat)) :
    Option CEv × CSys × (Ctx → Nat) :=
  Classical.choose (fairSchedOk_exists code decl hw n q)

/-- The scheduler's state after `n` steps from `u₀`. -/
noncomputable def fairSched (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) : Nat → CSys × (Ctx → Nat)
  | 0 => (u₀, fun _ => 0)
  | n + 1 => (fairSchedOut code decl hw n (fairSched code decl hw u₀ n)).2

/-- The label of step `n` of the scheduled run. -/
noncomputable def fairLabel (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (n : Nat) : Option CEv :=
  (fairSchedOut code decl hw n (fairSched code decl hw u₀ n)).1

theorem fairSched_ok (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (n : Nat) :
    FairSchedOk code decl hw n (fairSched code decl hw u₀ n)
      (fairLabel code decl hw u₀ n, fairSched code decl hw u₀ (n + 1)) :=
  Classical.choose_spec (fairSchedOk_exists code decl hw n (fairSched code decl hw u₀ n))

/-- A context is last served no later than the current step. -/
theorem fairSched_last_le (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) :
    ∀ n c, (fairSched code decl hw u₀ n).2 c ≤ n := by
  intro n
  induction n with
  | zero => intro c; exact Nat.le_refl 0
  | succ n ih =>
    intro c
    obtain ⟨_, hen, hnone⟩ := fairSched_ok code decl hw u₀ n
    by_cases he : ∃ c, Enabled code decl hw (fairSched code decl hw u₀ n).1 c
    · obtain ⟨c', _, _, _, _, _, _, _, hl, _⟩ := hen he
      change (fairSched code decl hw u₀ (n + 1)).2 c ≤ n + 1
      rw [hl]
      by_cases hc : c = c'
      · subst hc
        rw [fairSched_upd_self]
      · rw [fairSched_upd_other _ _ hc]
        exact Nat.le_succ_of_le (ih c)
    · change (fairSched code decl hw u₀ (n + 1)).2 c ≤ n + 1
      rw [(hnone he).2]
      exact Nat.le_succ_of_le (ih c)

/-- What step `n` does to the times last served: either it serves `c'` at `n + 1` and acts with it, or it
    leaves every time unchanged. -/
theorem fairSched_last_step (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (n : Nat) :
    (∃ c' r v d cell w rd, fairLabel code decl hw u₀ n = some (.act c' r v d cell w rd) ∧
      (fairSched code decl hw u₀ (n + 1)).2 = upd (fairSched code decl hw u₀ n).2 c' (n + 1) ∧
      ∀ c, Enabled code decl hw (fairSched code decl hw u₀ n).1 c →
        Nat.pair ((fairSched code decl hw u₀ n).2 c') c' ≤ Nat.pair ((fairSched code decl hw u₀ n).2 c) c) ∨
    ((∀ c, ¬ Enabled code decl hw (fairSched code decl hw u₀ n).1 c) ∧
      (fairSched code decl hw u₀ (n + 1)).2 = (fairSched code decl hw u₀ n).2) := by
  obtain ⟨_, hen, hnone⟩ := fairSched_ok code decl hw u₀ n
  by_cases he : ∃ c, Enabled code decl hw (fairSched code decl hw u₀ n).1 c
  · exact Or.inl (hen he)
  · exact Or.inr ⟨fun c hc => he ⟨c, hc⟩, (hnone he).2⟩

/-- The scheduler never lets the outside act: every label is an action of a context or nothing. -/
theorem fairLabel_kind (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (n : Nat) :
    fairLabel code decl hw u₀ n = none ∨ ∃ c r v d cell w rd, fairLabel code decl hw u₀ n = some (.act c r v d cell w rd) := by
  obtain ⟨_, hen, hnone⟩ := fairSched_ok code decl hw u₀ n
  by_cases he : ∃ c, Enabled code decl hw (fairSched code decl hw u₀ n).1 c
  · obtain ⟨c, r, v, d, cell, w, rd, hl, _⟩ := hen he
    exact Or.inr ⟨c, r, v, d, cell, w, rd, hl⟩
  · exact Or.inl (hnone he).1

end Gabbro.Core.Ref
