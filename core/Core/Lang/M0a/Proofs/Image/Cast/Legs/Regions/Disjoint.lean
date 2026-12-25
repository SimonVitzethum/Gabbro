module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Regions.Fates

/-
  The regions of a run of a program of several contexts are disjoint (`Cast.disjoint`), also over time and across
  threads: where memory is used again, the region that lay there ended before, in happens-before. A room comes to
  another thread only through the host, which hands it out after it took it back.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (Allocates EndsRegion FreesFrom CrashBetween SHb LiveAt)
open Gabbro.Core.S.Ledger (How Sites Sight Few Book Annals howOf norm)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {f i j k m n : Nat} {o : How} {μ ν : Sight} {t t' u : S.Thread} {r q : Nat × Nat} {tr : S.STrace}
  {ls : List (Nat × Nat × Nat)} {x : List Exchange} {needs : Nat → List Nat}

theorem Off.meets (h : Off r q) (h1 : 8 * r.1 < 8 * q.1 + 8 * q.2) (h2 : 8 * q.1 < 8 * r.1 + 8 * r.2) : False :=
  h.elim (fun h => Nat.not_lt_of_le (up h) h2) fun h => Nat.not_lt_of_le (up h) h1

/-- The host hands a range out after it took it back. -/
theorem handed (hf : f < i) (hi : tr.thread f = some k) (hk : tr.thread i = some k)
    (hu : S.Unmaps tr img i (8 * r.1, 8 * r.2)) (h1 : i < m) (hm : MapsAt tr img m (8 * q.1, 8 * q.2))
    (ho : ¬ Off r q) (h2 : m < n) (h3 : tr.thread m = some j) (h4 : tr.thread n = some j)
    (hc : ¬ CrashBetween tr i m) : SHb tr img f n := by
  obtain ⟨s, k₁, a, args, ps, a1, a2⟩ := hu
  obtain ⟨s', k₂, a', args', r', ps', b1, b2⟩ := hm
  refine .trans (same_thread hf hi hk) (.trans (.sync ⟨h1, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    ⟨s, k₁, a, args, ps, _, s', k₂, a', args', r', ps', _, a1, a2, b1, b2, ?_, ?_, hc⟩))))))))⟩) (same_thread h2 h3 h4))
  · exact Nat.lt_of_not_le fun h => ho (off_words (.inr h))
  · exact Nat.lt_of_not_le fun h => ho (off_words (.inl h))

/-- **What a thread has where a region lay, it has behind the end of that region.** -/
theorem Cast.Fate.behind {γ : Nat → Tale} (L : Z.Latched Q) (P : Z.Plots ls) (E : Z.Estate γ s)
    (h : Z.Fate tr img γ s n m k r) (hc : ¬ CrashBetween tr m n) (h1 : s.threads j = some t) (h2 : t.done = false)
    (ht : tr.thread n = some j) (h3 : Z.Owns (γ j) q) (h4 : ¬ Z.Hand (γ j) q) (ho : ¬ Off r q) :
    ∃ f, FreesFrom tr img m f (8 * r.1) ∧ SHb tr img f n := by
  cases h with
  | live a1 a2 a3 =>
    rcases E.off L P a1 a2 h1 h2 a3.owns h3 with ⟨rfl, rfl⟩ | h5
    · exact absurd a3 h4
    · exact absurd h5 ho
  | fixed a1 a2 a3 a4 a5 =>
    refine ⟨_, a1, ?_⟩
    rcases h3 with h3 | h3
    · rcases a5.off L P h3 (E.mem a4) (E.mem h1) with ⟨h5, _⟩ | h5
      · cases E.one a4 h1 h5
        exact same_thread a2 a3 ht
      · exact absurd h5 ho
    · exact absurd (E.room_off L P h1 h2 h3 a5 (E.mem a4)).symm ho
  | room a1 a2 a3 a4 a5 a6 =>
    refine ⟨_, a1, ?_⟩
    rcases h3 with h3 | h3
    · exact absurd (.inr (Nat.le_trans (h3.below L P (E.mem h1)) a4)) ho
    · cases a6 with
      | due b1 b2 b3 =>
        have b4 : r ∈ (γ k).rooms := by
          rw [Tale.rooms, b3]
          exact .head _
        by_cases hj : k = j
        · subst hj
          exact same_thread a2 a3 ht
        · exact absurd (E.housed.across b1 b2 h1 h2 hj r b4 q h3) ho
      | kept _ b1 => exact absurd (b1 _ _ h1 h2 q h3) ho
      | gone b1 b2 b3 b4 b5 =>
        rcases b5 _ _ h1 h2 q h3 with h5 | ⟨m', c1, c2, c3, c4⟩
        · exact absurd h5 ho
        · exact handed b1 a3 b3 b4 c1 c4 ho c2 c3 ht fun h => hc (crash_wider h
            (Nat.le_of_lt (Nat.lt_trans a1.1 b1)) (Nat.le_of_lt c2))

section run

variable {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState} (O : Z.Ok img os hw Q) (R : Z.Orders needs)
  (P : Z.Plots ls) (N : Z.Racked) (hap : S.Ledger.Apart os)
  (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)

include O R P N hap h

/-- **Every region the threads made, along a run.** -/
theorem Cast.fates : ∀ n ≤ tr.length, Z.Estate (γ n) (V n) ∧ ∀ m < n, ∀ b a l, Allocates tr img m b a l →
    ¬ CrashBetween tr m n → ∃ k r, b = 8 * r.1 ∧ a = 8 * r.2 ∧ tr.thread m = some k ∧
      Z.Fate tr img (γ n) (V n) n m k r := by
  intro n
  induction n with
  | zero =>
    refine fun _ => ⟨?_, nofun⟩
    rw [h.tale, h.state]
    refine .start O (fun k u hu => ?_) rfl
    change (if k = 0 then some _ else none) = _ at hu
    split at hu
    · assumption
    · cases hu
  | succ n ih =>
    intro hn
    obtain ⟨E, ih⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
    obtain ⟨rfl, hp⟩ := h.passed n hn _ _ hq
    rcases hp.goes with ⟨rfl, h1, _⟩ | ⟨he, _, _, h1⟩
    · rw [h1]
      refine ⟨.start O (fun k u hu => crash_only hp.step hu) ?_, fun m hm b a l h2 h3 => ?_⟩
      · have h2 : ∀ {z s'}, S.SStep img.code os hw z .crash s' → s'.mapped = os.loaded := fun h => by cases h; rfl
        exact h2 hp.step
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with h4 | rfl
        · exact absurd ⟨n, _, h4, Nat.lt_succ_self n, hq⟩ h3
        · obtain ⟨_, _, _, h2⟩ := h2
          cases (S.Ledger.op_idle (os := os) (img := img) hq rfl).symm.trans h2
    have hc : ∀ s, tr[n]? ≠ some (s, .crash) := fun s h3 => by
      cases hq.symm.trans h3
      exact he
    have calm : ∀ {m}, ¬ CrashBetween tr m (n + 1) → ¬ CrashBetween tr m n := fun h2 h3 =>
      h2 (crash_wider h3 (Nat.le_refl _) (Nat.le_succ n))
    rcases Cast.turn h1 hp.step he with ⟨h2, h3, h4⟩ | ⟨i, o, μ, ν, t, t', T, _⟩
    · obtain ⟨a1, _, a2⟩ := idle_step hp.step he h2 h3
      have hop := S.Ledger.op_idle (os := os) (img := img) hq h2
      rw [h4]
      refine ⟨E.idle a1 (idle_back a2), fun m hm b a l h5 h6 => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with h7 | rfl
      · obtain ⟨k, r, b1, b2, b3, b4⟩ := ih m h7 b a l h5 (calm h6)
        exact ⟨k, r, b1, b2, b3, b4.idle hc hop a1 a2⟩
      · obtain ⟨_, _, _, h5⟩ := h5
        cases hop.symm.trans h5
    · obtain ⟨_, hD⟩ := hp.tales
      obtain ⟨_, _, x, ht, _⟩ := Cast.pointed O R h n (Nat.le_of_succ_le hn) i t T.stepped.before
      refine ⟨E.turn O hD.few hap T, fun m hm b a l h5 h6 => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with h7 | rfl
      · obtain ⟨k, r, b1, b2, b3, b4⟩ := ih m h7 b a l h5 (calm h6)
        exact ⟨k, r, b1, b2, b3, b4.turn O hap O.latched P N E ht T hq hD.few hc⟩
      · exact T.fate O O.latched P N E ht hq h5

/-- What a step of the run makes. -/
theorem Cast.made {b a l : Nat} (hx : Allocates tr img n b a l) : ∃ j r t, b = 8 * r.1 ∧ a = 8 * r.2 ∧
    tr.thread n = some j ∧ (V n).threads j = some t ∧ t.done = false ∧ Z.Owns (γ n j) r ∧ ¬ Z.Hand (γ n j) r ∧
      Z.Estate (γ n) (V n) := by
  obtain ⟨k, p, ly, hx'⟩ := hx
  have hn := S.Ledger.op_lt hx'
  obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
  obtain ⟨rfl, hs, h1⟩ := Cast.went h hn hq
  have none : howOf os e = none → False := fun h2 => by cases (S.Ledger.op_idle hq h2).symm.trans hx'
  rcases h1 with ⟨rfl, _⟩ | ⟨_, ⟨h2, _⟩ | ⟨i, o, μ, ν, t, t', T⟩⟩
  · exact (none rfl).elim
  · exact (none h2).elim
  obtain ⟨_, _, x, ht, _⟩ := Cast.pointed O R h n (Nat.le_of_lt hn) i t T.stepped.before
  have E := (Cast.fates O R P N hap h n (Nat.le_of_lt hn)).1
  obtain ⟨r, a1, a2, _, a3, a4, _⟩ := T.makes O.latched P O.main N E ht hq ⟨k, p, ly, hx'⟩
  exact ⟨i, r, t, a1, a2, thread_how hq T.stepped.how, T.stepped.before, T.runs, a3, a4, E⟩

/-- **Memory is used again only behind the end of the region that lay there**, whichever thread had it. -/
theorem Cast.reused {c c' b a l b' a' l' : Nat} (h0 : c < c') (h1 : Allocates tr img c b a l)
    (h2 : Allocates tr img c' b' a' l') (h3 : b < b' + a') (h4 : b' < b + a) :
    CrashBetween tr c c' ∨ ∃ f, FreesFrom tr img c f b ∧ SHb tr img f c' := by
  by_cases hc : CrashBetween tr c c'
  · exact .inl hc
  · refine .inr ?_
    obtain ⟨j, q, t, rfl, rfl, b1, b2, b3, b4, b5, E⟩ := Cast.made O R P N hap h h2
    obtain ⟨_, _, _, h2⟩ := h2
    obtain ⟨k, r, rfl, rfl, _, a4⟩ := (Cast.fates O R P N hap h c' (Nat.le_of_lt (op_inside h2))).2 c h0 _ _ _ h1 hc
    exact a4.behind O.latched P E hc b2 b3 b1 b4 b5 fun h5 => h5.meets h3 h4

/-- **The regions of the threads are disjoint.** -/
theorem Cast.disjoint (hls : ls = img.decl.locks) : S.Disjoint tr img := by
  have live_one : ∀ {i c c' b a l b' a' l'}, LiveAt tr img c i → LiveAt tr img c' i → Allocates tr img c b a l →
      Allocates tr img c' b' a' l' → b < b' + a' → b' < b + a → ¬ c < c' := fun hl hl' h1 h2 h3 h4 h0 => by
    obtain ⟨_, _, _, a1, a2, a3, a4⟩ := hl
    obtain ⟨_, _, _, _, a5, _⟩ := hl'
    obtain ⟨rfl, _, _⟩ := h1.same a1
    have a5 := S.shb_lt a5
    rcases Cast.reused O R P N hap h h0 h1 h2 h3 h4 with b1 | ⟨f, b1, b2⟩
    · exact a3 (crash_wider b1 (Nat.le_refl _) (Nat.le_of_lt a5))
    · have b3 := Nat.lt_trans (S.shb_lt b2) a5
      rcases a4 f b1.1 (b1.2.1.elim (fun h => .inl ⟨_, h⟩) fun h => .inr (.inr h)) b1.2.2 with rfl | b4
      · exact Nat.lt_irrefl _ b3
      · exact Nat.lt_asymm b3 (S.shb_lt b4)
  refine ⟨fun c b a l h1 => ?_, fun c b a l k p ly h1 x hx => ?_, fun i c c' b a l b' a' l' hl hl' h1 h2 h3 h4 => ?_,
    fun c c' b a l b' a' l' h0 h1 h2 h3 h4 => Cast.reused O R P N hap h h0 h1 h2 h3 h4⟩
  · obtain ⟨j, r, t, rfl, rfl, _, a1, a2, a3, _, E⟩ := Cast.made O R P N hap h h1
    refine ⟨⟨Nat.mul_pos (Nat.succ_pos 7) (E.pos a1 a2 a3), Nat.mul_mod_right 8 _, Nat.mul_mod_right 8 _⟩,
      fun q hq => ?_⟩
    obtain ⟨l', b1, b2, b3⟩ := P.locks q (hls ▸ hq)
    rw [b2, b3]
    have b4 : Off r (Z.latch (.next l'), 2) := by
      rcases a3 with a3 | a3
      · exact a3.no_lock O.latched P (E.mem a1) b1
      · refine .inr (Nat.le_trans ?_ (E.high a1 a2 r a3))
        have b5 := (O.latched.under (.turn l') b1).2.1
        rw [P.pair l' b1] at b5
        exact b5
    exact b4.imp up up
  · have hn := S.Ledger.op_lt h1
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[c]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
    obtain ⟨rfl, hs, h2⟩ := Cast.went h hn hq
    have none : howOf os e = none → False := fun h2 => by cases (S.Ledger.op_idle hq h2).symm.trans h1
    rcases h2 with ⟨rfl, _⟩ | ⟨_, ⟨h2, _⟩ | ⟨i, o, μ, ν, t, t', T⟩⟩
    · exact (none rfl).elim
    · exact (none h2).elim
    rw [S.Ledger.op_read hq T.stepped.step T.stepped.before T.stepped.how] at h1
    obtain ⟨op, _, h3⟩ := Option.map_eq_some_iff.mp h1
    cases op <;> cases h3
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    rfl
  · rcases Nat.lt_trichotomy c c' with h0 | h0 | h0
    · exact absurd h0 (live_one hl hl' h1 h2 h3 h4)
    · exact h0
    · exact absurd h0 (live_one hl' hl h2 h1 h4 h3)

end run

end Gabbro.Core.Lang.M0a.OnS
