module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Leaks.Leaks

/-
  A region a running thread has is there since the step that made it (`Cast.opened`): no crash, no end of it and no
  other region at its place came since, and it is the only thread that ends it (`Cast.ended_by`). So it is live at
  every step of its thread (`Cast.alive`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (SHb Allocates EndsRegion CrashBetween HoldsWith LiveAt)
open Gabbro.Core.S.Ledger (How Sites Sight Few Book Annals howOf)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {γ γ' : Nat → Tale} {a b c f g i j k l m n : Nat} {o : How} {μ ν : Sight} {t t' u : S.Thread} {r q : Nat × Nat}
  {tr : S.STrace} {needs : Nat → List Nat} {ls : List (Nat × Nat × Nat)} {x : List Exchange}

/-- Thread `k` made the region `r` at step `m`, and up to step `n` it is there: no crash, no end of it and no other
    region at its place. -/
structure Made (tr : S.STrace) (img : S.SImage) (n m k : Nat) (r : Nat × Nat) : Prop where
  lt : m < n
  thread : tr.thread m = some k
  smooth : Smooth tr m n
  alloc : Allocates tr img m (8 * r.1) (8 * r.2) 0
  opened : Open tr img m (8 * r.1) n
  last : ∀ c a l, m < c → c < n → ¬ Allocates tr img c (8 * r.1) a l

theorem Made.next (h : Made tr img n m k r) (hc : ∀ s, tr[n]? ≠ some (s, .crash)) (h1 : ¬ EndsRegion tr img n (8 * r.1))
    (h2 : ∀ a l, ¬ Allocates tr img n (8 * r.1) a l) : Made tr img (n + 1) m k r :=
  ⟨Nat.lt_succ_of_lt h.lt, h.thread, h.smooth.next hc, h.alloc, h.opened.next hc h1, fun c a l h3 h4 =>
    (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h4)).elim (h.last c a l h3) fun h5 => h5 ▸ h2 a l⟩

/-- A region that is there was there at each step since it was made. -/
theorem Made.earlier (h : Made tr img n m k r) (h1 : m < i) (h2 : i ≤ n) : Made tr img i m k r :=
  ⟨h1, h.thread, h.smooth.sub (Nat.le_refl m) h2, h.alloc, h.opened.earlier h1 h2, fun c a l h3 h4 =>
    h.last c a l h3 (Nat.lt_of_lt_of_le h4 h2)⟩

/-- What was made at the last step is there. -/
theorem Made.new (h1 : tr.thread n = some k) (hc : ∀ s, tr[n]? ≠ some (s, .crash))
    (h : Allocates tr img n (8 * r.1) (8 * r.2) 0) : Made tr img (n + 1) n k r :=
  ⟨Nat.lt_succ_self n, h1, fun m s h2 h3 h4 => by
    cases Nat.le_antisymm h2 (Nat.le_of_lt_succ h3)
    exact hc s h4, h, ⟨Nat.lt_succ_self n, nothing_between, fun _ h2 h3 => absurd h2
      (Nat.not_lt_of_le (Nat.le_of_lt_succ h3))⟩, fun _ _ _ h2 h3 =>
        absurd h2 (Nat.not_lt_of_le (Nat.le_of_lt_succ h3))⟩

/-- Two makings of regions at one place that are both there are one. -/
theorem Made.same (h : Made tr img n m k r) (h' : Made tr img n c j q) (he : r.1 = q.1) : m = c ∧ k = j := by
  have h1 : m = c := by
    rcases Nat.lt_trichotomy m c with h2 | h2 | h2
    · exact absurd (he ▸ h'.alloc) (h.last c _ _ h2 h'.lt)
    · exact h2
    · exact absurd (he ▸ h.alloc) (h'.last m _ _ h2 h.lt)
  subst h1
  exact ⟨rfl, Option.some.inj (h.thread.symm.trans h'.thread)⟩

section turn

variable (L : Z.Latched Q) (P : Z.Plots ls) (N : Z.Racked) (E : Z.Estate γ s) (ht : Z.Tells (γ i) x)
  (T : Z.Turn img os hw Q s e s' γ γ' i o μ ν t t') (hq : tr[n]? = some (s, e))

include L P N E ht T hq

/-- A step after which a thread still has a region did not end it. -/
theorem Cast.Turn.still (h0 : Z.mem 0) (h1 : s.threads k = some u) (h2 : u.done = false) (h3 : Z.Hand (γ k) r)
    (h4 : k = i → Z.Hand (γ' k) r) : ¬ EndsRegion tr img n (8 * r.1) := fun h => by
  obtain ⟨_, q, h5, h6, h7, _⟩ := T.finishes L P h0 N E ht hq h
  have h5 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) h5
  rcases E.off L P T.stepped.before T.runs h1 h2 h6.owns h3.owns with ⟨rfl, rfl⟩ | h8
  · exact ((h7 q).mp (h4 rfl)).2 rfl
  · exact absurd h5.symm (off_ne h8 (E.pos T.stepped.before T.runs h6.owns) (E.pos h1 h2 h3.owns))

end turn

section run

variable {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState} (O : Z.Ok img os hw Q) (R : Z.Orders needs)
  (P : Z.Plots ls) (N : Z.Racked) (hap : S.Ledger.Apart os)
  (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)

include O R P N hap h

/-- **What a running thread has is there** since it made it. -/
theorem Cast.opened : ∀ n ≤ tr.length, ∀ k u r, (V n).threads k = some u → u.done = false → Z.Hand (γ n k) r →
    ∃ m, Made tr img n m k r := by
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
    intro _ k u r _ _ h1
    rw [h.tale] at h1
    exact absurd h1 fresh
  | succ n ih =>
    intro hn k u r hu hd hr
    have hn' := Nat.le_of_succ_le hn
    have ih := ih hn'
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
    obtain ⟨rfl, hs, ⟨rfl, h2⟩ | ⟨he, h2⟩⟩ := Cast.went h hn hq
    · rw [h2] at hr
      exact absurd hr fresh
    have hc : ∀ s, tr[n]? ≠ some (s, .crash) := fun s h3 => by
      cases hq.symm.trans h3
      exact he
    rcases h2 with ⟨h2, h3⟩ | ⟨j, o, μ, ν, t, t', T⟩
    · rw [h3] at hr
      cases h4 : (V n).threads k with
      | some u' =>
        obtain ⟨_, a1, _, _, a2⟩ := Cast.slot h (fun m s a1 a2 => by
          cases Nat.le_antisymm a1 (Nat.le_of_lt_succ a2)
          exact hc s) (Nat.le_succ n) h4 hn
        cases hu.symm.trans a1
        have h5 : u'.done = false := (Bool.eq_false_or_eq_true _).resolve_left fun h5 => by
          cases hd.symm.trans (a2 h5)
        obtain ⟨m, h6⟩ := ih k u' r h4 h5 hr
        have hop := S.Ledger.op_idle (img := img) hq h2
        refine ⟨m, h6.next hc (fun h7 => ?_) fun _ _ h7 => ?_⟩
        · rcases h7 with ⟨_, h7⟩ | h7 | h7 <;> cases hop.symm.trans h7
        · obtain ⟨_, _, _, h7⟩ := h7
          cases hop.symm.trans h7
      | none =>
        obtain ⟨_, _, _, _, _, rfl, _⟩ := S.Ledger.calm_none hs he.calm h4 (by rw [hu]; exact nofun)
        cases h2
    obtain ⟨_, _, x, ht, _⟩ := Cast.pointed O R h n hn' j t T.stepped.before
    have E := (Cast.fates O R P N hap h n hn').1
    have stay : ∀ {k u}, (V n).threads k = some u → u.done = false → Z.Hand (γ n k) r → (k = j → Z.Hand (γ (n + 1) k) r)
        → ∃ m, Made tr img (n + 1) m k r := fun hu hd h3 h4 =>
      let ⟨m, h5⟩ := ih _ _ r hu hd h3
      ⟨m, h5.next hc (T.still O.latched P N E ht hq O.main hu hd h3 h4)
        (T.none_made O.latched P N E ht hq O.main hu hd h3)⟩
    rcases T.who hu with ⟨rfl, _⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, c, _, _, h5⟩
    · rcases T.came O.latched P O.main N E ht hq hr with h6 | h6
      · exact stay T.stepped.before T.runs h6 fun _ => hr
      · exact ⟨n, .new (thread_how hq T.stepped.how) hc h6⟩
    · rw [h5] at hr
      exact stay h4 hd hr fun h6 => absurd h6 h3
    · rw [h5] at hr
      exact absurd hr fresh

/-- A step that ends a region is one of the thread that made it. -/
theorem Cast.ended_by (h1 : Allocates tr img m b a l) (h2 : m < f) (h3 : EndsRegion tr img f b)
    (h4 : ∀ c a l, m < c → c < f → ¬ Allocates tr img c b a l) :
    ∃ k r, tr.thread f = some k ∧ b = 8 * r.1 ∧ Z.Hand (γ f k) r ∧ Made tr img f m k r := by
  have hop : ∃ o, tr.op img f = some o := by rcases h3 with ⟨_, h3⟩ | h3 | h3 <;> exact ⟨_, h3⟩
  obtain ⟨_, hop⟩ := hop
  have hf := S.Ledger.op_lt hop
  obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[f]? = some q := ⟨_, List.getElem?_eq_getElem hf⟩
  obtain ⟨rfl, k, o, μ, ν, t, t', x, T, _, ht⟩ := Cast.at_turn O R h hq (op_how hq hop)
  have E := (Cast.fates O R P N hap h f (Nat.le_of_lt hf)).1
  obtain ⟨_, r, rfl, h6, _⟩ := T.finishes O.latched P O.main N E ht hq h3
  obtain ⟨c, h7⟩ := Cast.opened O R P N hap h f (Nat.le_of_lt hf) k t r T.stepped.before T.runs h6
  have h8 : m = c := by
    rcases Nat.lt_trichotomy m c with h8 | h8 | h8
    · exact absurd h7.alloc (h4 c _ _ h8 h7.lt)
    · exact h8
    · exact absurd h1 (h7.last m _ _ h8 h2)
  subst h8
  exact ⟨k, r, thread_how hq T.stepped.how, rfl, h6, h7⟩

/-- **A region that is there is live** where its making is before, and every end of it that comes is behind. -/
theorem Cast.live (h1 : Made tr img i m k r) (h2 : SHb tr img m i)
    (h3 : ∀ f, i < f → tr.thread f = some k → EndsRegion tr img f (8 * r.1) → Made tr img f m k r → SHb tr img i f) :
    LiveAt tr img m i := by
  refine ⟨_, _, _, h1.alloc, h2, h1.smooth.calm, fun f h4 h5 h6 => ?_⟩
  rcases Nat.lt_trichotomy f i with h7 | h7 | h7
  · exact absurd h5 (h1.opened.whole f h4 h7)
  · exact .inl h7
  · obtain ⟨j, q, a1, a2, _, a3⟩ := Cast.ended_by O R P N hap h h1.alloc h4 h5 h6
    cases h1.thread.symm.trans a3.thread
    refine .inr (h3 f h7 a1 h5 ⟨h4, h1.thread, a3.smooth, h1.alloc, a2 ▸ a3.opened, a2 ▸ a3.last⟩)

/-- A region of its own is live at each step of a thread. -/
theorem Cast.alive (h1 : Made tr img i m k r) (hk : tr.thread i = some k) : LiveAt tr img m i :=
  Cast.live O R P N hap h h1 (same_thread h1.lt h1.thread hk) fun _ h2 h3 _ _ => same_thread h2 hk h3

end run

end Gabbro.Core.Lang.M0a.OnS
