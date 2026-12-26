module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Leaks.Order

/-
  Where a thread of a program of several contexts ends, it leaves no region behind and holds no lock (`Cast.noLeak`):
  what it made it ended, the places it was given it gave back, and what was given back to it, it ended.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (SHb Allocates EndsRegion FreesFrom CrashBetween HoldsAt)
open Gabbro.Core.S.Ledger (How Sites Sight Few Book Annals howOf)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {a b c g i j k l m n : Nat} {tr : S.STrace}
  {needs : Nat → List Nat} {ls : List (Nat × Nat × Nat)} {w : List (Nat × Exchange)} {s : S.SState} {u : S.Thread}

theorem Smooth.trans (h : Smooth tr a b) (h1 : Smooth tr b c) : Smooth tr a c := fun m s h2 h3 =>
  (Nat.lt_or_ge m b).elim (h m s h2) fun h4 => h1 m s h4 h3

/-- The last step with `p` before step `i`. -/
theorem last_step {p : Nat → Prop} (h : p a) : ∀ {i}, a < i → ∃ c, a ≤ c ∧ c < i ∧ p c ∧ ∀ m, c < m → m < i → ¬ p m
  | i + 1, h1 => by
    by_cases h2 : p i
    · exact ⟨i, Nat.le_of_lt_succ h1, Nat.lt_succ_self i, h2, fun m h3 h4 => absurd h3 (Nat.not_lt_of_le
        (Nat.le_of_lt_succ h4))⟩
    · have h3 : a < i := (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1)).resolve_right fun h3 => h2 (h3 ▸ h)
      obtain ⟨c, h4, h5, h6, h7⟩ := last_step h h3
      exact ⟨c, h4, Nat.lt_succ_of_lt h5, h6, fun m h8 h9 => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h9)).elim (h7 m h8)
        fun h10 => h10 ▸ h2⟩

theorem frees_ends (h : FreesFrom tr img c m b) : EndsRegion tr img m b :=
  h.2.1.elim (fun h => .inl ⟨_, h⟩) fun h => .inr (.inr h)

theorem Cast.Fate.freed {γ : Nat → Tale} {r : Nat × Nat} (h : Z.Fate tr img γ s n m k r) (h1 : ¬ Z.Hand (γ k) r) :
    ∃ f, FreesFrom tr img m f (8 * r.1) ∧ f < n ∧ tr.thread f = some k := by
  cases h with
  | live _ _ h2 => exact absurd h2 h1
  | fixed h2 h3 h4 => exact ⟨_, h2, h3, h4⟩
  | room h2 h3 h4 => exact ⟨_, h2, h3, h4⟩

section run

variable {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState} (O : Z.Ok img os hw Q) (R : Z.Orders needs)
  (P : Z.Plots ls) (N : Z.Racked) (G : Z.Gives) (hap : S.Ledger.Apart os)
  (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)

include O h

/-- The context of a thread is that of its lines. -/
theorem Cast.ctx_at (h0 : Z.entry 0 = 0) (h1 : img.decl.ctxOf (0, 0) = some 0) (hm : ∀ n ≤ tr.length, ∀ k u,
    (V n).threads k = some u → Z.mem (γ n k).ctx) (hn : n < tr.length) (hc : tr.ctx img n k = some c) :
    (γ n k).ctx = c ∧ ∃ u, (V n).threads k = some u := by
  obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
  obtain ⟨rfl, _⟩ := Cast.went h hn hq
  rw [S.STrace.ctx, S.STrace.threadAt, hq] at hc
  obtain ⟨u, hu, hc⟩ := Option.bind_eq_some_iff.mp hc
  replace hu : (V n).threads k = some u := hu
  refine ⟨?_, u, hu⟩
  rw [Cast.entries h h0 n (Nat.le_of_lt hn) k u hu] at hc
  by_cases h2 : (γ n k).ctx = 0
  · rw [h2, h0, h1] at hc
    exact h2.trans (Option.some.inj hc)
  · exact Option.some.inj ((O.context _ (hm n (Nat.le_of_lt hn) k u hu) h2).symm.trans hc)

include R P N G hap

/-- **A place that was given back to context `0` is ended** when that ends. -/
theorem Cast.returned (h1 : g < i) (h2 : Smooth tr g i) (hj : (V g).threads j = some u) (hc : (γ g j).ctx ≠ 0)
    (hk : tr.thread i = some k) (hl : l ∈ Z.gifts (γ g j).ctx) (hm : Z.mem (γ g j).ctx)
    (L : Z.Left tr img γ V i k w) (h0 : (γ i k).ctx = 0) (hQ : ∀ a r, ¬ S.HoldsLock tr img k 0 i a r) :
    ∃ c s l', Allocates tr img c (8 * Z.latch (.cell l)) s l' ∧ c < i ∧
      (∀ m s' l', c < m → m < i → ¬ Allocates tr img m (8 * Z.latch (.cell l)) s' l') ∧
      ∃ f, c < f ∧ EndsRegion tr img f (8 * Z.latch (.cell l)) ∧ SHb tr img f i := by
  have hi := Nat.le_of_lt (S.Ledger.thread_lt hk)
  obtain ⟨y, S, h3, h4⟩ := L.stop
  obtain ⟨t, ht, hd⟩ := L.runs
  have E := (Cast.fates O R P N hap h i hi).1
  obtain ⟨_, d1, _, d2, _⟩ := Cast.slot h h2 (Nat.le_of_lt h1) hj hi
  -- context 0 handed the place over, so it had made it
  have h5 : .hand l (γ g j).ctx ∈ w.map Prod.snd ++ y := by
    refine (G.stop L.mem h4).2 ?_ _ ?_ l hl
    · rintro ⟨t1, v, t2, h5, h6⟩
      obtain ⟨w₁, a, w₂, rfl, rfl⟩ := split_log h5 h3
      obtain ⟨r, h7⟩ := L.log.held h6
      exact hQ a r h7
    · rw [startsOf_append]
      refine List.mem_append_left _ ?_
      rw [← L.log.kids, ← d2]
      exact E.kids d1 ht h0 (by rw [d2]; exact hc)
  have h5 := (List.mem_append.mp h5).resolve_right fun h5 => h3 _ h5 trivial
  obtain ⟨⟨m, e⟩, h6, h7⟩ := List.mem_map.mp h5
  cases h7
  obtain ⟨a1, a2, a3, a4, a5⟩ := L.log.seen _ h6
  replace a4 : tr.op img m = _ := a4
  obtain ⟨u', b1, _⟩ := Cast.op_slot O R h a4 a2
  obtain ⟨m₀, b2, _, b3, b4⟩ := Cast.had O R h P N hap m (Nat.le_trans (Nat.le_of_lt a1) hi) k u' _ b1 a5
  -- the last region made there
  obtain ⟨c, c1, c2, ⟨s, l', c3⟩, c4⟩ := last_step
    (p := fun c => ∃ s l', Allocates tr img c (8 * Z.latch (.cell l)) s l') ⟨_, _, b4⟩ (Nat.lt_trans b2 a1)
  refine ⟨c, s, l', c3, c2, fun m s' l' h8 h9 h10 => c4 m h8 h9 ⟨_, _, h10⟩, ?_⟩
  have c5 : ¬ CrashBetween tr c i := ((b3.trans a3).sub c1 (Nat.le_refl i)).calm
  obtain ⟨k', r, e1, _, _, e2⟩ := (Cast.fates O R P N hap h i hi).2 c c2 _ _ _ c3 c5
  replace e1 : Z.latch (.cell l) = r.1 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) e1
  obtain ⟨e3, e4⟩ := G.seat hm l hl
  have e5 : Z.Fixed (γ i k).ctx (Z.seat l) := .inr ⟨h0, rfl, l, e4⟩
  have e6 : 0 < (Z.seat l).2 := e5.pos
  rw [e1]
  cases e2 with
  | live f1 f2 f3 =>
    rcases E.off O.latched P f1 f2 ht hd f3.owns (.inl e5) with ⟨rfl, _⟩ | f4
    · exact absurd f3 (L.bare r)
    · exact absurd e1.symm (off_ne f4 (E.pos f1 f2 f3.owns) e6)
  | fixed f1 f2 f3 f4 f5 =>
    rcases f5.off O.latched P e5 (E.mem f4) L.mem with ⟨f6, _⟩ | f6
    · cases E.one f4 ht f6
      exact ⟨_, f1.1, frees_ends f1, same_thread f2 f3 hk⟩
    · exact absurd e1.symm (off_ne f6 f5.pos e6)
  | room _ _ _ f1 =>
    exact absurd (e1 ▸ f1) (Nat.not_le_of_lt (O.latched.under (.cell l) e3).2.1)

omit P N G hap in
/-- No thread forces another one out. -/
theorem Cast.no_stop : ¬ tr.stops img i j := fun ⟨_, _, n, _, _, _, _, hq, h1, _⟩ => by
  obtain ⟨rfl, _, _, _, _, _, _, _, T, _⟩ := Cast.at_turn O R h hq fun h2 => by
    rw [howOf] at h2
    cases h2
  obtain ⟨_, h2, _, h3⟩ := T.called
  rw [O.host.io] at h1
  replace h1 : n = 8 := Nat.eq_of_beq_eq_true h1
  rw [h1] at h2
  rcases T.tale with ⟨v, _, ha⟩ | ⟨h4, _⟩
  · generalize ({ γ i _ with line := v } : Tale) = g at ha
    generalize γ (i + 1) _ = g' at ha
    cases ha with
    | held h4 | drop h4 | given h4 | enter h4 | leave h4 | lent h4 | noted h4 | lock _ h4 | unlock _ h4 =>
      exact h4.code h3
    | map h4 | noRoom h4 | asked h4 | denied h4 | unmap h4 | send h4 | look h4 | miss h4 | wait h4 | intr h4
      | exit h4 | joined _ _ _ h4
      | started _ _ _ h4 | refused _ _ _ h4 => exact absurd (h2.symm.trans h4.num) (by decide)
  · exact h4.1.2 h3

omit R P N G hap in
/-- The end of a thread is a step of its own. -/
theorem Cast.ending (hs : V tr.length = s) (h1 : tr.ends i k ∨ tr.endsEnd s i k) : ∃ e, tr[i]? = some (V i, e) ∧
    howOf os e = some (k, .gone) ∧ tr.thread i = some k := by
  have none : ∀ {z e}, tr[i]? = some (z, e) → ¬ S.Ledger.Tame e → e ≠ .crash → False := fun {z e} hq h1 h2 => by
    rcases (Cast.went h (List.getElem?_eq_some_iff.mp hq).1 hq).2.2 with ⟨h3, _⟩ | ⟨h3, _⟩
    · exact h2 h3
    · exact h1 h3
  have done : ∀ {z : S.SState} {b}, (z.threads k).map S.Thread.done = some b → ∃ u, z.threads k = some u ∧ u.done = b :=
    fun h => Option.map_eq_some_iff.mp h
  have own : ∀ {z e}, tr[i]? = some (z, e) → (z.threads k).map S.Thread.done = some false →
      ((V (i + 1)).threads k).map S.Thread.done = some true → ∃ e, tr[i]? = some (V i, e) ∧
        howOf os e = some (k, .gone) ∧ tr.thread i = some k := fun {z e} hq h2 h3 => by
    obtain ⟨u, a1, a2⟩ := done h2
    obtain ⟨v, b1, b2⟩ := done h3
    obtain ⟨rfl, _⟩ := Cast.went h (List.getElem?_eq_some_iff.mp hq).1 hq
    obtain ⟨_, c1, c2⟩ := Cast.own_ends h hq a1 a2 b1 b2
    exact ⟨e, hq, c1, c2⟩
  have next : ((tr[i + 1]?).bind fun p => p.1.threads k).map S.Thread.done = some true →
      ((V (i + 1)).threads k).map S.Thread.done = some true := fun h2 => by
    obtain ⟨u, h2, h3⟩ := Option.map_eq_some_iff.mp h2
    obtain ⟨⟨z, e⟩, h4, h5⟩ := Option.bind_eq_some_iff.mp h2
    obtain ⟨rfl, _⟩ := Cast.went h (List.getElem?_eq_some_iff.mp h4).1 h4
    exact Option.map_eq_some_iff.mpr ⟨u, h5, h3⟩
  rcases h1 with (⟨_, _, _, _, _, _, h1, h2, h3⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩) |
    (⟨_, _, _, _, _, _, h1, h2, h3, h4⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩)
  · exact own h1 h2 (next h3)
  · exact (none h1 id nofun).elim
  · exact (none h1 id nofun).elim
  · exact own h1 h2 (by rw [h3, hs]; exact h4)
  · exact (none h1 id nofun).elim
  · exact (none h1 id nofun).elim

variable (h0 : Z.entry 0 = 0) (h1 : img.decl.ctxOf (0, 0) = some 0) (hE : S.LockExclusive tr img)
  (hp : ∀ i b, tr.op img i ≠ some (.protect b))

include h0 h1 hE hp

/-- **What a thread holds at its end is ended before**, unless it made or gave it back itself. -/
theorem Cast.bare_end {e : S.SEv} (hq : tr[i]? = some (V i, e)) (he : howOf os e = some (k, .gone))
    (hk : tr.thread i = some k) (hQ : ∀ a r, ¬ S.HoldsLock tr img k 0 i a r) (hh : HoldsAt tr img k b i) :
    ∃ c s l', Allocates tr img c b s l' ∧ c < i ∧ (∀ m s' l', c < m → m < i → ¬ Allocates tr img m b s' l') ∧
      ∃ f, c < f ∧ EndsRegion tr img f b ∧ SHb tr img f i := by
  have hi := (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨w, L⟩ := Cast.left O R P N G hap h hq he
  cases hh with
  | stopped _ _ h2 =>
    exact absurd h2 (Cast.no_stop O R h)
  | @given _ _ _ g _ _ h2 h3 h4 _ h5 =>
    have h6 := S.shb_lt h2
    rcases h4 with ⟨s, l, h4, h7, _⟩ | ⟨keep, c, h4, h7⟩ | ⟨_, _, h4, _⟩
    · obtain ⟨k', r, rfl, _, a1, a2⟩ := (Cast.fates O R P N hap h i (Nat.le_of_lt hi)).2 g h6 _ _ _ h4 h3
      cases h7.symm.trans a1
      obtain ⟨f, a3, a4, a5⟩ := a2.freed (L.bare r)
      exact absurd (.inr (.inl (frees_ends a3))) (h5 f (same_thread a3.1 h7 a5) (same_thread a4 a5 hk))
    · obtain ⟨⟨z, e'⟩, hq'⟩ : ∃ q, tr[g]? = some q := ⟨_, List.getElem?_eq_getElem (Nat.lt_trans h6 hi)⟩
      obtain ⟨rfl, j, o, μ, ν, t, t', _, T, hc, _⟩ := Cast.at_turn O R h hq' (op_how hq' h4)
      have hj := thread_how hq' T.stepped.how
      have hg := Nat.le_of_lt (Nat.lt_trans h6 hi)
      have h8 := smooth_of h3 hj
      obtain ⟨w', L'⟩ := Cast.logged O R h G N g hg j t T.stepped.before
      obtain ⟨y, l, b1, rfl, b2⟩ := T.gives O G N hc hq' L'.tells L'.keyed h4
      obtain ⟨rfl, u, hu⟩ := Cast.ctx_at O h h0 h1 (fun n hn k u hu => ((Cast.pointed O R h n hn) k u hu).1)
        (Nat.lt_trans h6 hi) h7
      obtain ⟨_, _, _, b3, _⟩ := Cast.slot h h8 (Nat.le_of_lt h6) hu (Nat.le_of_lt hi)
      rcases b2 with ⟨_, _, b4, b5, _⟩ | ⟨b4, b5, b6, _⟩
      · obtain ⟨m, c1, c2, c3, c4⟩ := Cast.gave O R P N G hap h hE h6 h8 hj hk
          (fun l h9 => by cases h4.symm.trans h9) L' b1 (b3 ▸ b5) hu L (b3 ▸ b4)
        exact absurd (.inl ⟨c3, _, _, c4⟩) (h5 m c1 c2)
      · have b7 : S.word (8 * Z.latch (.cell l)) = 8 * Z.latch (.cell l) :=
          Nat.mod_eq_of_lt (O.latched.under (.cell l) (G.seat hc l b6).1).2.2
        rw [b7]
        exact Cast.returned O R P N G hap h h6 h8 T.stepped.before b4 hk b6 hc L (b3.trans b5) hQ
    · exact absurd h4 (hp _ _)

/-- **Where a thread ends, no region and no lock is left.** -/
theorem Cast.noLeak (hcold : tr.Cold) (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hw' : ∀ i d, tr.op img i ≠ some (.switchDomain d))
    (hs : V tr.length = s) : S.NoLeak tr img s := by
  refine ⟨fun i k b h2 h3 => ?_, fun i k h2 l j r => ?_⟩
  · rcases h2 with ⟨h2, _⟩ | ⟨d, _, h2⟩
    · obtain ⟨e, hq, he, hk⟩ := Cast.ending O h hs h2
      obtain ⟨c, s, l', a1, a2, a3, a4⟩ := Cast.bare_end O R P N G hap h h0 h1 hE hp hq he hk
        (fun a r => h.unlocked hcold hmap hun hq he) h3
      exact ⟨c, s, l', a1, a2, a3, .inl a4⟩
    · exact absurd h2 (hw' i d)
  · have gone : tr.ends i k ∨ tr.endsEnd s i k → ¬ S.HoldsLock tr img k l i j r := fun h2 => by
      obtain ⟨e, hq, he, _⟩ := Cast.ending O h hs h2
      exact h.unlocked hcold hmap hun hq he
    rcases h2 with h2 | h2 | h2 | ⟨d, _, h2⟩
    · exact gone (.inl h2)
    · exact gone (.inr h2)
    · exact absurd h2 (Cast.no_stop O R h)
    · exact absurd h2 (hw' i d)

end run

end Gabbro.Core.Lang.M0a.OnS
