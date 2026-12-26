module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Handed

/-
  The place of a lock ends only behind the end of every context that was started (`Cast.awaited`), so it is live while a
  started context runs (`Cast.lent_live`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (SHb Allocates EndsRegion CrashBetween HoldsWith LiveAt)
open Gabbro.Core.S.Ledger (How Sites Sight Few Book Annals howOf)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {b c f g i j k l m n : Nat} {o : How} {μ ν : Sight} {t t' u : S.Thread} {r : Nat × Nat} {tr : S.STrace}
  {needs : Nat → List Nat} {ls : List (Nat × Nat × Nat)} {x : List Exchange}

/-- Where a thread ends the place of a lock, it has waited for every context it started. -/
theorem Cast.Turn.sheds {γ γ' : Nat → Tale} (L : Z.Latched Q) (P : Z.Plots ls) (hm : Z.mem 0) (N : Z.Racked)
    (G : Z.Gives) (E : Z.Estate γ s) (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') (hq : tr[n]? = some (s, e))
    (ht : Z.Tells (γ k) x) (hk : Z.Keyed (γ k).ctx x (γ k).line.regs) (hl : l ∈ Z.locks)
    (hs : (Z.img 0).cell l = some (Z.latch (.cell l))) (h : EndsRegion tr img n (8 * (Z.seat l).1)) :
    ∀ c ∈ startsOf x, .wait c ∈ x := by
  have hc := E.mem T.stepped.before
  have h7 := T.finishes L P hm N E ht hq h
  obtain ⟨h1, q, h2, h3, _⟩ := h7
  replace h2 : q.1 = Z.latch (.cell l) := (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) h2).symm
  have ha : ∃ r, (img.ann μ.t.rip = some (.finishRegion r true) ∨ img.ann μ.t.rip = some (.finishPrivate r)) ∧
      μ.t.reg r = 8 * q.1 := by
    rw [h2]
    replace h1 : tr.op img n = some (.finishRegion (8 * Z.latch (.cell l)) true) ∨
      tr.op img n = some (.finishPrivate (8 * Z.latch (.cell l))) := h1
    generalize 8 * Z.latch (.cell l) = z at h1 ⊢
    rw [S.Ledger.op_read hq T.stepped.step T.stepped.before T.stepped.how] at h1
    rw [show μ.t.rip = t.rip by rw [T.sees]; rfl, show μ.t.reg = t.reg by rw [T.sees]; rfl]
    rcases h1 with h1 | h1 <;> obtain ⟨o, h4, h5⟩ := Option.map_eq_some_iff.mp h1 <;> rw [h4] <;> cases o <;> cases h5
    · exact ⟨_, .inl rfl, rfl⟩
    · exact ⟨_, .inr rfl, rfl⟩
  obtain ⟨r, h4, h5⟩ := ha
  have h6 := L.under (.cell l) hl
  have h8 : Z.Fixed 0 (Z.seat l) := .inr ⟨rfl, rfl, l, hs⟩
  rcases T.tale with ⟨v, hv, ha⟩ | ⟨h9, _⟩
  · obtain ⟨y, a1, a2, a3⟩ := ht.dull N G hc hk hv
    have a4 := Tale.rooms_on (g := γ k) hv
    have a5 := E.high T.stepped.before T.runs
    rw [← a4] at a5
    generalize hy : ({ γ k with line := v } : Tale) = g at ha a2 a5
    have hx : (γ k).ctx = g.ctx := by rw [← hy]
    rw [hx] at hc
    generalize γ' k = g' at ha
    have done : (∀ c ∈ startsOf (x ++ y), .wait c ∈ x ++ y) → ∀ c ∈ startsOf x, .wait c ∈ x := fun h c h1 =>
      (List.mem_append.mp (h c (by rw [startsOf_append]; exact List.mem_append_left _ h1))).resolve_right
        fun h => a1 _ h trivial
    cases ha with
    | @drop c J u v r' b z d1 d2 d3 =>
      rcases h4 with h4 | h4 <;> cases d1.ann.symm.trans h4
      have d4 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (d2.symm.trans h5)
      have d5 := a5 (b, z) d3
      exact absurd (d4.trans h2 ▸ d5 : Z.top ≤ Z.latch (.cell l)) (Nat.not_le_of_lt h6.2.1)
    | @leave c J u r' d1 d2 d3 =>
      rcases h4 with h4 | h4 <;> cases d1.ann.symm.trans h4
      have d4 := (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (d2.symm.trans h5)).trans h2
      exact absurd (d4 ▸ P.first (.cell l) hl c hc) (Nat.lt_irrefl _)
    | held d1 | given d1 | enter d1 | lent d1 | lock _ d1 | unlock _ d1 =>
      rcases h4 with h4 | h4 <;> cases d1.ann.symm.trans h4
    | map d1 | noRoom d1 | asked d1 | denied d1 | unmap d1 | send d1 | look d1 | miss d1 | wait d1 | intr d1
      | exit d1 | joined _ _ _ d1
      | started _ _ _ d1 | refused _ _ _ d1 => rcases h4 with h4 | h4 <;> cases d1.ann.symm.trans h4
    | noted d1 _ d2 =>
      rcases h4 with h4 | h4 <;> cases d1.ann.symm.trans h4
      · cases d2 with
        | more _ hx => cases hx
        | free e1 e2 _ =>
          have e3 := (a2 rfl).here
          exact done (G.closes hc e3 (N.names hc e3 (by rw [e1]; exact nofun) (by rw [e2]; exact nofun)))
      · cases d2 with
        | more _ hx => cases hx
  · rcases h4 with h4 | h4 <;> cases h9.1.1.symm.trans h4

section run

variable {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState} (O : Z.Ok img os hw Q) (R : Z.Orders needs)
  (P : Z.Plots ls) (N : Z.Racked) (G : Z.Gives) (hap : S.Ledger.Apart os) (h0 : Z.entry 0 = 0)
  (hz : img.decl.ctxOf (0, 0) = some 0) (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)

include O R P N G hap h h0 hz

/-- **The place of a lock ends behind the end of every context that was started.** -/
theorem Cast.awaited (hl : l ∈ Z.locks) (hs : (Z.img 0).cell l = some (Z.latch (.cell l))) (hk : tr.thread f = some 0)
    (hu : (V f).threads k = some u) (hc : (γ f k).ctx ≠ 0) (he : EndsRegion tr img f (8 * (Z.seat l).1)) :
    u.done = true ∧ ∃ e, tr.ends e k ∧ tr.thread e = some k ∧ SHb tr img e f ∧ Smooth tr e f := by
  have hf := S.Ledger.thread_lt hk
  have hop : ∃ o, tr.op img f = some o := by rcases he with ⟨_, h3⟩ | h3 | h3 <;> exact ⟨_, h3⟩
  obtain ⟨_, hop⟩ := hop
  obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[f]? = some q := ⟨_, List.getElem?_eq_getElem hf⟩
  obtain ⟨rfl, j, o, μ, ν, t, t', _, T, _, _⟩ := Cast.at_turn O R h hq (op_how hq hop)
  cases hk.symm.trans (thread_how hq T.stepped.how)
  have E := (Cast.fates O R P N hap h f (Nat.le_of_lt hf)).1
  obtain ⟨w, L⟩ := Cast.logged O R h G N f (Nat.le_of_lt hf) 0 t T.stepped.before
  obtain ⟨_, a1, a2⟩ := Cast.lead h f (Nat.le_of_lt hf)
  have a3 := E.kids hu T.stepped.before a2 hc
  rw [L.kids] at a3
  obtain ⟨⟨n, e⟩, a4, a5⟩ := List.mem_map.mp (T.sheds O.latched P O.main N G E hq L.tells L.keyed hl hs he _ a3)
  cases a5
  obtain ⟨b1, b2, b3, b4, j, v, b5, b6, b7, b8, _⟩ := L.seen _ a4
  replace b4 : tr.op img n = some (.join (γ f k).ctx) := b4
  replace b1 : n < f := b1
  have hn := Nat.lt_trans b1 hf
  -- the thread that ended is that of the context
  obtain ⟨v', c1, c2, c3, c4⟩ := Cast.slot h b3 (Nat.le_of_lt b1) b5 (Nat.le_of_lt hf)
  have c5 := Cast.entries h h0 f (Nat.le_of_lt hf) j v' c1
  rw [c2, b7] at c5
  have c6 : (γ f j).ctx = (γ f k).ctx := by
    by_cases c7 : (γ f j).ctx = 0
    · rw [c7, h0] at c5
      have c8 := O.context _ b8 hc
      have c9 : Z.entry (γ f k).ctx = 0 := congrArg Prod.fst c5
      rw [c9, hz] at c8
      exact absurd (Option.some.inj c8).symm hc
    · exact O.entry_one (E.mem c1) b8 c7 hc (congrArg Prod.fst c5).symm
  have c7 := E.one c1 hu c6
  subst c7
  cases c1.symm.trans hu
  obtain ⟨e, d1⟩ := Cast.over h n hn j v b5 b6
  obtain ⟨⟨s, e'⟩, hq'⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
  obtain ⟨f1, f2, f3, th, th', v'', f4, f5, f6, f7, f8, f9⟩ := (h.passed n hn _ _ hq').2.world.ended j e d1
  cases b5.symm.trans f7
  have d2 := (Cast.ending O h rfl (.inl f1)).choose_spec.2.2
  refine ⟨c4 b6, e, f1, d2, .trans (.sync ⟨f2, .inr (.inr (.inr (.inr (.inr (.inl ⟨j, th, th', _, f1, f4, f5, f6,
    ?_, b4, f3⟩)))))⟩) (same_thread b1 b2 hk), (smooth_of f3 d2).trans b3⟩
  rw [f9.symm.trans b7]
  exact O.context _ b8 hc

omit h0 hz G in
/-- A place that is there is made by nobody else. -/
theorem Cast.no_second (hl : l ∈ Z.locks) (hs : (Z.img 0).cell l = some (Z.latch (.cell l)))
    (M : Made tr img n m 0 (Z.seat l)) {a z : Nat} : ¬ Allocates tr img n (8 * (Z.seat l).1) a z := fun h1 => by
  obtain ⟨j, r, t, h2, _, _, h3, h4, h5, h6, E⟩ := Cast.made O R P N hap h h1
  have h7 : Z.Fixed 0 (Z.seat l) := .inr ⟨rfl, rfl, l, hs⟩
  replace h2 : (Z.seat l).1 = r.1 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) h2
  have h8 : (γ n j).ctx = 0 ∧ r = Z.seat l := by
    rcases h5 with h5 | h5
    · exact (h5.off O.latched P h7 (E.mem h3) O.main).resolve_right fun h8 =>
        off_ne h8 h5.pos h7.pos h2.symm
    · exact absurd (h2 ▸ E.high h3 h4 r h5 : Z.top ≤ (Z.seat l).1)
        (Nat.not_le_of_lt (O.latched.under (.cell l) hl).2.1)
  have hn := Nat.le_of_lt (S.Ledger.op_lt h1.choose_spec.choose_spec.choose_spec)
  obtain ⟨u, a1, a2⟩ := Cast.lead h n hn
  cases E.one h3 a1 (h8.1.trans a2.symm)
  obtain ⟨k', q, a3, _, a4, a5⟩ := (Cast.fates O R P N hap h n hn).2 m M.lt _ _ _ M.alloc M.smooth.calm
  cases M.thread.symm.trans a4
  obtain ⟨f, a6, a7, _⟩ := a5.freed fun a6 => h6 (by
    have a8 := (E.off O.latched P a1 (by cases h3.symm.trans a1; exact h4) a1 (by cases h3.symm.trans a1; exact h4)
      a6.owns (.inl (a2.symm ▸ h7))).resolve_right fun a8 =>
        off_ne a8 (E.pos a1 (by cases h3.symm.trans a1; exact h4) a6.owns) h7.pos
          (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) a3).symm
    rw [h8.2, ← a8.2]
    exact a6)
  exact M.opened.whole f a6.1 a7 (a3 ▸ frees_ends a6)

/-- **A place that was handed over is live while its context runs.** -/
theorem Cast.lent_live (hl : l ∈ Z.locks) (hs : (Z.img 0).cell l = some (Z.latch (.cell l)))
    (hk : tr.thread i = some k) (hu : (V i).threads k = some u) (hd : u.done = false) (hc : (γ i k).ctx ≠ 0)
    (H : Z.Handed tr img γ V i k l g) : ∃ m, Made tr img i m 0 (Z.seat l) ∧ LiveAt tr img m i ∧
      ∀ f, g < f → f < i → ¬ EndsRegion tr img f (8 * (Z.seat l).1) := by
  have hi := Nat.le_of_lt (S.Ledger.thread_lt hk)
  have hg := S.shb_lt H.before
  obtain ⟨u0, a1, a2⟩ := Cast.op_slot O R h H.op H.thread
  obtain ⟨m, M⟩ := Cast.opened O R P N hap h g (Nat.le_trans (Nat.le_of_lt hg) hi) 0 u0 _ a1 a2 H.hand
  obtain ⟨v, b1, b2⟩ := H.there
  -- an end of the place finds the thread of the context over
  have over : ∀ f, g ≤ f → Made tr img f m 0 (Z.seat l) →
      EndsRegion tr img f (8 * (Z.seat l).1) → i ≤ f ∧ (i < f → SHb tr img i f) := by
    intro f h1 h3 h4
    obtain ⟨j, r, c1, _, _, c2⟩ := Cast.ended_by O R P N hap h h3.alloc h3.lt h4 h3.last
    have hf := Nat.le_of_lt (S.Ledger.thread_lt c1)
    cases h3.thread.symm.trans c2.thread
    obtain ⟨uf, c3, _, c4, c5⟩ := Cast.slot h (h3.smooth.sub (Nat.le_of_lt M.lt) (Nat.le_refl f)) h1 b1 hf
    obtain ⟨c6, e, c7, c8, c9, d1⟩ := Cast.awaited O R P N G hap h0 hz h hl hs c1 c3 (by rw [c4, b2]; exact hc) h4
    rcases Nat.lt_or_ge f i with d3 | d3
    · obtain ⟨_, d4, _, _, d5⟩ := Cast.slot h (H.smooth.sub h1 (Nat.le_refl i)) (Nat.le_of_lt d3) c3 hi
      cases d4.symm.trans hu
      cases hd.symm.trans (d5 c6)
    refine ⟨d3, fun _ => ?_⟩
    rcases Nat.lt_trichotomy e i with d4 | rfl | d4
    · exact absurd c7 (Cast.unended O h (d1.sub (Nat.le_refl e) d3) d4 hi hu hd)
    · exact c9
    · exact .trans (same_thread d4 hk c8) c9
  have made : ∀ n, g ≤ n → n ≤ i → Made tr img n m 0 (Z.seat l) := fun n h1 => by
    induction n, h1 using Nat.le_induction with
    | base => exact fun _ => M
    | succ n h1 ih =>
      intro h2
      have h3 := ih (Nat.le_of_succ_le h2)
      exact h3.next (fun s h4 => H.smooth n s h1 h2 h4) (fun h4 => Nat.not_lt_of_le (over n h1 h3 h4).1 h2)
        fun a z => Cast.no_second O R P N hap h hl hs h3
  have M' := made i (Nat.le_of_lt hg) (Nat.le_refl i)
  exact ⟨m, M', Cast.live O R P N hap h M' (.trans (same_thread M.lt M.thread H.thread) H.before) fun f h1 _ h3 h4 =>
    (over f (Nat.le_of_lt (Nat.lt_trans hg h1)) h4 h3).2 h1, fun f h1 h2 => M'.opened.whole f (Nat.lt_trans M.lt h1) h2⟩

end run

end Gabbro.Core.Lang.M0a.OnS
