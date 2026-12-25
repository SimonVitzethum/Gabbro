module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Regions.Returned

/-
  What became of each region the threads made since the last crash (`Cast.Fate`): its thread has it, or ended it, and
  then it lies at a fixed place of its context, or was a room of the thread. Step by step (`Cast.Fate.turn`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (Allocates EndsRegion FreesFrom)
open Gabbro.Core.S.Ledger (How Sites Sight Few howOf norm)

/-- What became before step `n` of the region `r` that thread `k` made at step `m`. -/
inductive Cast.Fate (Z : Cast) (tr : S.STrace) (img : S.SImage) (γ : Nat → Tale) (s : S.SState) (n m k : Nat)
    (r : Nat × Nat) : Prop where
  | live {t : S.Thread} : s.threads k = some t → t.done = false → Z.Hand (γ k) r → Open tr img m (8 * r.1) n →
      (∀ c a l, m < c → c < n → ¬ Allocates tr img c (8 * r.1) a l) → Fate Z tr img γ s n m k r
  | fixed {f : Nat} {t : S.Thread} : FreesFrom tr img m f (8 * r.1) → f < n → tr.thread f = some k →
      s.threads k = some t → Z.Fixed (γ k).ctx r → Fate Z tr img γ s n m k r
  | room {f : Nat} : FreesFrom tr img m f (8 * r.1) → f < n → tr.thread f = some k → Z.top ≤ r.1 → 0 < r.2 →
      Returned tr img γ s n f k r → Fate Z tr img γ s n m k r

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {γ γ' : Nat → Tale} {f i j k m n : Nat} {o : How} {μ ν : Sight} {t t' u : S.Thread} {r q : Nat × Nat} {tr : S.STrace}
  {ls : List (Nat × Nat × Nat)} {x : List Exchange}

theorem Open.next {c b : Nat} (h : Open tr img c b n) (hc : ∀ s, tr[n]? ≠ some (s, .crash))
    (h1 : ¬ EndsRegion tr img n b) :
    Open tr img c b (n + 1) :=
  ⟨Nat.lt_succ_of_lt h.lt, S.Ledger.no_crash h.calm hc, fun f h2 h3 h4 => by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h3) with h5 | rfl
    · exact h.whole f h2 h5 h4
    · exact h1 h4⟩

section turn

variable (O : Z.Ok img os hw Q) (hap : S.Ledger.Apart os) (L : Z.Latched Q) (P : Z.Plots ls) (N : Z.Racked)
  (E : Z.Estate γ s) (ht : Z.Tells (γ i) x) (T : Z.Turn img os hw Q s e s' γ γ' i o μ ν t t')
  (hq : tr[n]? = some (s, e))

include L P N E ht T hq

/-- A step makes no region where a thread has one. -/
theorem Cast.Turn.none_made (h0 : Z.mem 0) (h1 : s.threads k = some u) (h2 : u.done = false) (h3 : Z.Hand (γ k) r)
    (a l : Nat) : ¬ Allocates tr img n (8 * r.1) a l := fun h => by
  obtain ⟨q, h4, _, _, h5, h6, _⟩ := T.makes L P h0 N E ht hq h
  have h4 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) h4
  rcases E.off L P T.stepped.before T.runs h1 h2 h5 h3.owns with ⟨rfl, rfl⟩ | h7
  · exact h6 h3
  · exact off_ne h7 (E.pos T.stepped.before T.runs h5) (E.pos h1 h2 h3.owns) h4.symm

/-- A step that ends a region ends one of its own thread. -/
theorem Cast.Turn.own_end (h0 : Z.mem 0) (h1 : s.threads k = some u) (h2 : u.done = false) (h3 : Z.Hand (γ k) r)
    (h : EndsRegion tr img n (8 * r.1)) : k = i ∧
      (tr.op img n = some (.finishRegion (8 * r.1) true) ∨ tr.op img n = some (.finishPrivate (8 * r.1))) ∧
        (Z.Fixed (γ k).ctx r ∨ (γ' k).due = .gone r.1 r.2) := by
  obtain ⟨h4, q, h5, h6, _, h7⟩ := T.finishes L P h0 N E ht hq h
  have h5 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) h5
  rcases E.off L P T.stepped.before T.runs h1 h2 h6.owns h3.owns with ⟨rfl, rfl⟩ | h8
  · exact ⟨rfl, h4, h7⟩
  · exact absurd h5.symm (off_ne h8 (E.pos T.stepped.before T.runs h6.owns) (E.pos h1 h2 h3.owns))

include O hap

/-- **What becomes of a region, step by step.** -/
theorem Cast.Fate.turn (hf : Few s) (hc : ∀ s, tr[n]? ≠ some (s, .crash)) (h : Z.Fate tr img γ s n m k r) :
    Z.Fate tr img γ' s' (n + 1) m k r := by
  have E' := E.turn O hf hap T
  have ctx : ∀ {j u}, s.threads j = some u → (∃ u, s'.threads j = some u) ∧ (γ' j).ctx = (γ j).ctx := fun {j u} h1 => by
    by_cases hj : j = i
    · subst hj
      exact ⟨⟨_, T.stepped.behind⟩, T.ctx⟩
    · obtain ⟨h2, h3⟩ := T.others j hj u h1
      exact ⟨⟨_, h2⟩, by rw [h3]⟩
  cases h with
  | @live u h1 h2 h3 h4 h5 =>
    have h6 : ∀ c a l, m < c → c < n + 1 → ¬ Allocates tr img c (8 * r.1) a l := fun c a l h7 h8 => by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h8) with h9 | rfl
      · exact h5 c a l h7 h9
      · exact T.none_made L P N E ht hq O.main h1 h2 h3 a l
    by_cases h7 : EndsRegion tr img n (8 * r.1)
    · obtain ⟨rfl, h8, h9⟩ := T.own_end L P N E ht hq O.main h1 h2 h3 h7
      have h10 : FreesFrom tr img m n (8 * r.1) := ⟨h4.lt, h8, fun c a l a1 a2 => h5 c a l a1 a2⟩
      have h11 := thread_how hq T.stepped.how
      rcases h9 with h9 | h9
      · exact .fixed h10 (Nat.lt_succ_self n) h11 T.stepped.behind (T.ctx ▸ h9)
      · have hd : t'.done = false := by
          rcases Bool.eq_false_or_eq_true t'.done with hd | hd
          · rcases T.tale with ⟨v, _, ha⟩ | ⟨_, a1, _⟩
            · exact absurd (T.done.mp hd) (ha.waits.2 h9)
            · cases a1.symm.trans (T.done.mp hd)
          · exact hd
        have hr : r ∈ (γ' k).rooms := by
          rw [Tale.rooms, h9]
          exact .head _
        exact .room h10 (Nat.lt_succ_self n) h11 (E'.high T.stepped.behind hd r hr)
          (E'.housed.room T.stepped.behind hd r hr).1 (.due T.stepped.behind hd h9)
    · by_cases hk : k = i
      · subst hk
        have h8 := T.stays L P O.main N E ht hq h3 h7
        exact .live T.stepped.behind (T.alive N E ht h8) h8 (h4.next hc h7) h6
      · obtain ⟨h8, h9⟩ := T.others k hk u h1
        exact .live h8 h2 (h9 ▸ h3) (h4.next hc h7) h6
  | fixed h1 h2 h3 h4 h5 =>
    obtain ⟨⟨_, h6⟩, h7⟩ := ctx h4
    exact .fixed h1 (Nat.lt_succ_of_lt h2) h3 h6 (h7 ▸ h5)
  | room h1 h2 h3 h4 h5 h6 => exact .room h1 (Nat.lt_succ_of_lt h2) h3 h4 h5 (h6.turn O hap E hq h2 h5 T)

omit hap in
/-- What a step makes its thread has behind it. -/
theorem Cast.Turn.fate {b a l : Nat} (h : Allocates tr img n b a l) : ∃ k r, b = 8 * r.1 ∧ a = 8 * r.2 ∧
    tr.thread n = some k ∧ Z.Fate tr img γ' s' (n + 1) n k r := by
  obtain ⟨r, h1, h2, _, _, _, h3⟩ := T.makes L P O.main N E ht hq h
  have h4 := (h3 r).mpr (.inl rfl)
  exact ⟨i, r, h1, h2, thread_how hq T.stepped.how, .live T.stepped.behind (T.alive N E ht h4) h4
    ⟨Nat.lt_succ_self n, nothing_between, fun f h5 h6 => absurd h5 (Nat.not_lt_of_le (Nat.le_of_lt_succ h6))⟩
    fun c _ _ h5 h6 => absurd h5 (Nat.not_lt_of_le (Nat.le_of_lt_succ h6))⟩

end turn

theorem Cast.Fate.idle (h : Z.Fate tr img γ s n m k r) (hc : ∀ s, tr[n]? ≠ some (s, .crash)) (hop : tr.op img n = none)
    (h0 : s'.mapped = s.mapped) (h1 : ∀ j, (s.threads j = none → s'.threads j = none) ∧
      ∀ u, s.threads j = some u → ∃ u', s'.threads j = some u' ∧ norm u' = norm u) :
    Z.Fate tr img γ s' (n + 1) m k r := by
  cases h with
  | live h2 h3 h4 h5 h6 =>
    obtain ⟨u', h7, h8⟩ := (h1 k).2 _ h2
    refine .live h7 ((congrArg S.Thread.done h8).trans h3) h4 (h5.next hc fun h => ?_) fun c a l h9 h10 h11 => ?_
    · rcases h with ⟨_, h⟩ | h | h <;> cases hop.symm.trans h
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h10) with h12 | rfl
      · exact h6 c a l h9 h12 h11
      · obtain ⟨_, _, _, h11⟩ := h11
        cases hop.symm.trans h11
  | fixed h2 h3 h4 h5 h6 =>
    obtain ⟨u', h7, _⟩ := (h1 k).2 _ h5
    exact .fixed h2 (Nat.lt_succ_of_lt h3) h4 h7 h6
  | room h2 h3 h4 h5 h6 h7 => exact .room h2 (Nat.lt_succ_of_lt h3) h4 h5 h6 (h7.idle h0 h1)

end Gabbro.Core.Lang.M0a.OnS
