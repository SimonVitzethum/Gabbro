module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Leaks.Heard

/-
  What each thread of a run exchanged since it began, with the step of each exchange (`Cast.Log`, `Cast.logged`), and
  that a region a thread has was made (`Cast.had`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (Allocates)
open Gabbro.Core.S.Ledger (How Sites Sight Few Book Annals howOf)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {i j k n : Nat} {tr : S.STrace} {needs : Nat → List Nat} {ls : List (Nat × Nat × Nat)} {u : S.Thread} {r : Nat × Nat}

/-- What thread `k` exchanged before step `n`, and at which steps `w`. -/
structure Cast.Log (Z : Cast) (tr : S.STrace) (img : S.SImage) (γ : Nat → Nat → Tale) (V : Nat → S.SState) (n k : Nat)
    (w : List (Nat × Exchange)) : Prop where
  tells : Z.Tells (γ n k) (w.map Prod.snd)
  kids : (γ n k).kids = startsOf (w.map Prod.snd)
  sorted : w.Pairwise fun x y => x.1 ≤ y.1
  seen : ∀ x ∈ w, x.1 < n ∧ tr.thread x.1 = some k ∧ Smooth tr x.1 n ∧
    Z.Heard (tr.op img x.1) (γ x.1) (γ (x.1 + 1)) (V x.1) (V (x.1 + 1)) k x.2
  all : ∀ m < n, tr.thread m = some k → Smooth tr m n → ∀ l, tr.op img m = some (.release l) →
    ∃ v, (m, .unlock l v) ∈ w

theorem Smooth.next (h : Smooth tr i n) (h1 : ∀ s, tr[n]? ≠ some (s, .crash)) : Smooth tr i (n + 1) :=
  fun m s h2 h3 => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h3)).elim (h m s h2) fun h4 => h4 ▸ h1 s

theorem op_how {o : S.SOpV} (hq : tr[i]? = some (s, e)) (h : tr.op img i = some o) : howOf os e ≠ none := fun h1 => by
  cases (S.Ledger.op_idle hq h1).symm.trans h

section run

variable {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState} (O : Z.Ok img os hw Q) (R : Z.Orders needs)
  (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)

include O R h

/-- The thread of a step with a mark is there before it. -/
theorem Cast.op_slot {o : S.SOpV} (hop : tr.op img i = some o) (hk : tr.thread i = some k) :
    ∃ u, (V i).threads k = some u ∧ u.done = false := by
  have hi := S.Ledger.op_lt hop
  obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[i]? = some q := ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨_, j, _, _, _, t, _, _, T, _⟩ := Cast.at_turn O R h hq (op_how hq hop)
  cases hk.symm.trans (thread_how hq T.stepped.how)
  exact ⟨t, T.stepped.before, T.runs⟩

/-- **Every thread has a log.** -/
theorem Cast.logged (G : Z.Gives) (N : Z.Racked) : ∀ n ≤ tr.length, ∀ k u, (V n).threads k = some u →
    ∃ w, Z.Log tr img γ V n k w := by
  have fresh : ∀ {n k c}, γ n k = Z.start c → (∀ m < n, tr.thread m = some k → Smooth tr m n →
      ∀ l, tr.op img m ≠ some (.release l)) → ∃ w, Z.Log tr img γ V n k w := fun h1 h2 =>
    ⟨[], by rw [h1]; exact Z.tells_start _, by rw [h1]; rfl, .nil, nofun, fun m h3 h4 h5 l h6 => absurd h6
      (h2 m h3 h4 h5 l)⟩
  intro n
  induction n with
  | zero => exact fun _ k u _ => fresh (c := 0) (by rw [h.tale]) fun m hm => absurd hm (Nat.not_lt_zero m)
  | succ n ih =>
    intro hn k u hu
    have ih := ih (Nat.le_of_succ_le hn)
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
    obtain ⟨rfl, hs, ⟨rfl, h2⟩ | ⟨he, h2⟩⟩ := Cast.went h hn hq
    · refine fresh (c := 0) (by rw [h2]) fun m hm _ h3 => ?_
      exact absurd hq (h3 n _ (Nat.le_of_lt_succ hm) (Nat.lt_succ_self n))
    have hc : ∀ s, tr[n]? ≠ some (s, .crash) := fun s h3 => by
      cases hq.symm.trans h3
      exact he
    -- a thread whose tale stays, and that did not step
    have stay : ∀ {k u}, (V n).threads k = some u → γ (n + 1) k = γ n k → (∀ l, tr.thread n = some k →
        tr.op img n ≠ some (.release l)) → ∃ w, Z.Log tr img γ V (n + 1) k w := fun hu h3 h4 => by
      obtain ⟨w, a1, a2, a3, a4, a5⟩ := ih _ _ hu
      refine ⟨w, by rw [h3]; exact a1, by rw [h3]; exact a2, a3, fun x hx => ?_, fun m hm hk h5 l h6 => ?_⟩
      · obtain ⟨b1, b2, b3, b4⟩ := a4 x hx
        exact ⟨Nat.lt_succ_of_lt b1, b2, b3.next hc, b4⟩
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hm | rfl
        · exact a5 m hm hk (h5.sub (Nat.le_refl m) (Nat.le_succ n)) l h6
        · exact absurd h6 (h4 l hk)
    rcases h2 with ⟨h2, h3⟩ | ⟨j, o, μ, ν, t, t', T⟩
    · cases h4 : (V n).threads k with
      | some u' => exact stay h4 (by rw [h3]) fun l _ h5 => by cases (S.Ledger.op_idle hq h2).symm.trans h5
      | none =>
        obtain ⟨_, _, _, _, _, rfl, _⟩ := S.Ledger.calm_none hs he.calm h4 (by rw [hu]; exact nofun)
        cases h2
    have hj := thread_how hq T.stepped.how
    rcases T.who hu with ⟨rfl, _⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, c, _, _, h5⟩
    · obtain ⟨w, a1, a2, a3, a4, a5⟩ := ih _ _ T.stepped.before
      obtain ⟨_, hD⟩ := (h.passed n hn _ _ hq).2.tales
      obtain ⟨y, b1, b2, b3, b4⟩ := T.heard O G N hD.few
        (Cast.pointed O R h n (Nat.le_of_succ_le hn) k t T.stepped.before).1 hq a1
      have e1 : (w ++ y.map (Prod.mk n)).map Prod.snd = w.map Prod.snd ++ y := by
        rw [List.map_append, List.map_map]
        exact congrArg _ (List.map_id' y)
      refine ⟨w ++ y.map (Prod.mk n), by rw [e1]; exact b1, by rw [e1, startsOf_append, ← a2]; exact b2, ?_,
        fun x hx => ?_, fun m hm hk h5 l h6 => ?_⟩
      · refine List.pairwise_append.mpr ⟨a3, ?_, fun x hx y' hy => ?_⟩
        · exact List.pairwise_map.mpr (List.pairwise_iff_forall_sublist.mpr fun _ => Nat.le_refl n)
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
          exact Nat.le_of_lt (a4 x hx).1
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨c1, c2, c3, c4⟩ := a4 x hx
          exact ⟨Nat.lt_succ_of_lt c1, c2, c3.next hc, c4⟩
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
          refine ⟨Nat.lt_succ_self n, hj, fun m s h5 h6 => ?_, b3 z hz⟩
          cases Nat.le_antisymm h5 (Nat.le_of_lt_succ h6)
          exact hc s
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hm | rfl
        · obtain ⟨v, h7⟩ := a5 m hm hk (h5.sub (Nat.le_refl m) (Nat.le_succ n)) l h6
          exact ⟨v, List.mem_append_left _ h7⟩
        · obtain ⟨v, h7⟩ := b4 l h6
          exact ⟨v, List.mem_append_right _ (List.mem_map.mpr ⟨_, h7, rfl⟩)⟩
    · exact stay h4 h5 fun l h6 => absurd (Option.some.inj (h6.symm.trans hj)) h3
    · refine fresh h5 fun m hm hk h6 l h7 => ?_
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hm | rfl
      · obtain ⟨u', h8, _⟩ := Cast.op_slot O R h h7 hk
        cases (Cast.no_slot h (h6.sub (Nat.le_refl m) (Nat.le_succ n)) (Nat.le_of_lt hm) (Nat.le_of_succ_le hn)
          h4).symm.trans h8
      · exact h3 (Option.some.inj (hk.symm.trans hj))

variable (P : Z.Plots ls) (N : Z.Racked) (hap : S.Ledger.Apart os)

include P N hap

/-- **What a thread has, it made** since the last crash. -/
theorem Cast.had : ∀ n ≤ tr.length, ∀ k u r, (V n).threads k = some u → Z.Hand (γ n k) r →
    ∃ m < n, tr.thread m = some k ∧ Smooth tr m n ∧ Allocates tr img m (8 * r.1) (8 * r.2) 0 := by
  have fresh : ∀ {c r}, ¬ Z.Hand (Z.start c) r := fun {c r} h1 => by
    have h2 : ∀ {m}, m ≠ 0 → Due.first m = .before := fun h => if_neg h
    rcases h1 with ⟨_, h1, h3, _⟩ | h1 | ⟨_, _, a, _, h1⟩
    · exact h3 (h2 h1)
    · have h1 := Mid.used_sub _ _ r h1
      cases h1
    · cases h1
  intro n
  induction n with
  | zero =>
    intro _ k u r _ h1
    rw [h.tale] at h1
    exact absurd h1 fresh
  | succ n ih =>
    intro hn k u r hu hr
    have ih := ih (Nat.le_of_succ_le hn)
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
    obtain ⟨rfl, hs, ⟨rfl, h2⟩ | ⟨he, h2⟩⟩ := Cast.went h hn hq
    · rw [h2] at hr
      exact absurd hr fresh
    have hc : ∀ s, tr[n]? ≠ some (s, .crash) := fun s h3 => by
      cases hq.symm.trans h3
      exact he
    have stay : ∀ {k u}, (V n).threads k = some u → Z.Hand (γ n k) r →
        ∃ m < n + 1, tr.thread m = some k ∧ Smooth tr m (n + 1) ∧ Allocates tr img m (8 * r.1) (8 * r.2) 0 :=
      fun hu h3 => let ⟨m, a1, a2, a3, a4⟩ := ih _ _ r hu h3; ⟨m, Nat.lt_succ_of_lt a1, a2, a3.next hc, a4⟩
    rcases h2 with ⟨h2, h3⟩ | ⟨j, o, μ, ν, t, t', T⟩
    · rw [h3] at hr
      cases h4 : (V n).threads k with
      | some u' => exact stay h4 hr
      | none =>
        obtain ⟨_, _, _, _, _, rfl, _⟩ := S.Ledger.calm_none hs he.calm h4 (by rw [hu]; exact nofun)
        cases h2
    rcases T.who hu with ⟨rfl, _⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, c, _, _, h5⟩
    · obtain ⟨_, _, x, ht, _⟩ := Cast.pointed O R h n (Nat.le_of_succ_le hn) k t T.stepped.before
      have E := (Cast.fates O R P N hap h n (Nat.le_of_succ_le hn)).1
      rcases T.came O.latched P O.main N E ht hq hr with h6 | h6
      · exact stay T.stepped.before h6
      · refine ⟨n, Nat.lt_succ_self n, thread_how hq T.stepped.how, fun m s h7 h8 => ?_, h6⟩
        cases Nat.le_antisymm h7 (Nat.le_of_lt_succ h8)
        exact hc s
    · rw [h5] at hr
      exact stay h4 hr
    · rw [h5] at hr
      exact absurd hr fresh

end run

end Gabbro.Core.Lang.M0a.OnS
