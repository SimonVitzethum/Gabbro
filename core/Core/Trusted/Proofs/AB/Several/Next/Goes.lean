module

public import Core.Trusted.Proofs.AB.Several.Next.Carried
public import Core.Trusted.Proofs.AB.Several.Next.Life
public import Core.Trusted.Proofs.AB.Several.Next.Runs
public import Core.Trusted.Proofs.Ideal.Later.Threads
public import Core.Trusted.Axiomatic.Thread.Exec

/-
  An execution of B with several contexts goes on with one more event of one of them (`ExecutionOfFrom.addsOf`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {hw : Hw} {e : Ev} {c : Ctx} {code : Code} {outside device : Ctx → Bool}
  {clearance dom0 : Ctx → Nat} {t0 : Ctx → TCtl} {img ua0 : Nat → Nat}

/-- An execution of B goes on with one more event of the context `c`, if the context has been started, follows its code
    there, reads the last update of a word, keeps to the rules of the runtime and ends a cell only after
    every step at which an outside party held it. -/
theorem ExecutionOfFrom.addsOf (h : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x)
    (hs : ∀ i e, x.event i = some e → e.Shared)
    (hd : ∀ s c₁ c' d, x.event s = some (.spawn c₁ c' d) → d = x.domain0 c')
    (ho : outside c = false) (ha : e.AddsOf c) (ht : x.Takes e) (hr : Runtime (x.snoc c e))
    (hb : c ≠ 0 → ∃ s c₀ d, x.event s = some (.spawn c₀ c d) ∧ ∀ k, s < k → k < x.size →
      ¬ (x.event k = some .crash ∨ x.event k = some .crashWarm))
    (hf : ∀ d i h, outside d = true → i < x.size → x.Holds d h i → (x.snoc c e).Ends x.size h.base h.gen →
      Hb (x.snoc c e) i x.size)
    {evs : List (Nat × Ev)} (he : x.EventsOf c evs)
    (hc : Thread (x.snoc c e) code hw c (t0 c) (evs ++ [(x.size, e)])) :
    ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 (x.snoc c e) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22,
    h23, h24, h25, h26, h27, h28, hh⟩ := h
  have K := snoc_kin h3 hh ha
  have old : ∀ {i d}, (x.snoc c e).event i = some d → d.AddsOf c ∨ (i < x.size ∧ x.event i = some d) := fun hh2 =>
    (snoc_cases h3 hh2).elim (fun hh3 => .inr hh3) fun hh3 => .inl (hh3.2 ▸ ha)
  have simple : ∀ {i d}, x.event i = some d → d.Shared := fun hh2 => hs _ _ hh2
  have nopre' : ∀ {i c₀ c' hs' s}, (x.snoc c e).event i ≠ some (.preempt c₀ c' hs' s) := fun hh2 =>
    (snoc_shared h3 hh ha hs ht _ _ hh2).elim
  refine ⟨h1, h2, K.wy, h4, hr,
    fun i l v h => (old h).elim False.elim fun h => h6 i l v h.2,
    fun i l v h => (old h).elim False.elim fun h => h7 i l v h.2,
    fun i l v h => (old h).elim False.elim fun h => ⟨(h8 i l v h.2).1.imp_right (And.imp_right
      fun ⟨a, ca, b, s, g, o, lb, p, d, ly, sh, h30, h31, h32, h33⟩ => by
        rw [← snoc_event (x := x) (c := c) (e := e) (h30.trans h.1)] at h33
        exact ⟨a, ca, b, s, g, o, lb, p, d, ly, sh, h30, h31, h32, h33⟩), (h8 i l v h.2).2⟩,
    fun i c pc r v h' npcc h => (old h).elim False.elim fun h => h9 i c pc r v h' npcc h.2,
    fun i c r v h => (old h).elim False.elim fun h => h10 i c r v h.2,
    fun i a b c h => (old h).elim False.elim fun h => h11 i a b c h.2,
    fun i l v h => (old h).elim False.elim fun h => h12 i l v h.2,
    fun i l v h => (old h).elim False.elim fun h => h13 i l v h.2,
    fun i a b cc h => (old h).elim False.elim fun h => h14 i a b cc h.2,
    fun i h => (old h).elim False.elim fun h => h15 i h.2,
    fun i h => (old h).elim False.elim fun h => h16 i h.2,
    fun i a b h => (old h).elim False.elim fun h => h17 i a b h.2,
    fun i h => (old h).elim False.elim fun h => h18 i h.2,
    fun i h => (old h).elim False.elim fun h => h19 i h.2,
    fun hm => multiCopy_snoc h3 hh hs ha ht ho (h20 hm),
    fun i a b h => (old h).elim False.elim fun h => h21 i a b h.2,
    fun i l h => (old h).elim False.elim fun h => h22 i l h.2,
    fun i cc d h => (old h).elim False.elim fun h => h23 i cc d h.2,
    fun i d h => (old h).elim False.elim fun h => h24 i d h.2,
    fun i l h => (old h).elim False.elim fun h => (simple h.2).elim,
    fun i a b cc h => (old h).elim False.elim fun h => (simple h.2).elim,
    fun i a b h => (old h).elim False.elim fun h => (simple h.2).elim, fun d => ?_, rfl⟩
  · by_cases hdcase : c = d
    · subst hdcase
      refine ⟨evs ++ [(x.size, e)], ⟨fun i d h h' => ?_, fun p hp => ?_, List.pairwise_append.mpr
        ⟨he.2.2.imp_of_mem fun {a b} _ hb h => (K.hb _ _ (h3.lt (he.2.1 b hb).1)).mpr h, .cons (fun _ h => by cases h)
          .nil, fun p hp q hq => ?_⟩⟩, fun _ => ⟨hc, fun hcne p hp hcr => ?_,
          fun j c₀ hs2 s hpre => absurd hpre nopre', fun j c₀ hs2 s hpre => absurd hpre nopre'⟩,
        fun h => absurd (ho.symm.trans h) Bool.false_ne_true⟩
      · rcases snoc_cases h3 h with ⟨-, h⟩ | ⟨rfl, rfl⟩
        · exact List.mem_append_left _ (he.1 _ _ h h')
        · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      · rcases List.mem_append.mp hp with hp | hp
        · have hlt := he.2.1 p hp
          exact ⟨K.old (h3.lt hlt.1) hlt.1, hlt.2⟩
        · cases List.mem_singleton.mp hp
          exact ⟨snoc_last (c := c), .inl ha.ctx_eq⟩
      · cases List.mem_singleton.mp hq
        have hlt := he.2.1 p hp
        have hp' := h3.lt hlt.1
        rcases hlt.2 with h2 | h2 | h2
        · exact Hb.po (Or.inr ⟨rfl, p.2, hlt.1, h2.1, h2.2⟩)
        · exact K.wy.crashOut _ _ (.inl (K.old hp' (hlt.1.trans (congrArg some h2)))) ⟨e, snoc_last (c := c)⟩ hp'
        · exact K.wy.crashOut _ _ (.inr (K.old hp' (hlt.1.trans (congrArg some h2)))) ⟨e, snoc_last (c := c)⟩ hp'
      · rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨evs0, hall, hth, -⟩ := h28 c
          obtain ⟨-, hspawn, -, -⟩ := hth ho
          obtain ⟨s, c₀, d₀, hev, hb1, hnot⟩ := hspawn hcne p (hall.1 _ _ (he.2.1 p hp).1 (he.2.1 p hp).2) hcr
          have hp' := h3.lt (he.2.1 p hp).1
          exact ⟨s, c₀, d₀, K.old (h3.lt hev) hev, (K.hb _ _ hp').mpr hb1,
            fun hcb => hnot (K.symm.crashBetween hp' hcb)⟩
        · cases List.mem_singleton.mp hp
          obtain ⟨s, c₀, d₀, hev, hno⟩ := hb hcne
          have hslt := h3.lt hev
          refine ⟨s, c₀, d₀, K.old hslt hev, ?_, ?_⟩
          · exact Hb.sw (Or.inr (Or.inr (Or.inl ⟨c₀, c, d₀, e, hslt, K.old hslt hev, snoc_last (c := c),
              ha.ctx_eq.1, ha.ctx_eq.2⟩)))
          · rintro ⟨k, hkcr, hb1, -⟩
            have hklt : k < x.size ∧ (x.event k = some .crash ∨ x.event k = some .crashWarm) := by
              rcases hkcr with hk2 | hk2 <;> rcases snoc_cases h3 hk2 with ⟨h1k, h2k⟩ | ⟨-, hdeq⟩
              · exact ⟨h1k, .inl h2k⟩
              · rw [← hdeq] at ha; exact ha.elim
              · exact ⟨h1k, .inr h2k⟩
              · rw [← hdeq] at ha; exact ha.elim
            exact hno k (K.wy.hbForward _ _ hb1) hklt.1 hklt.2
    · obtain ⟨evs', h30, h31, h32⟩ := h28 d
      have lt : ∀ {p}, p ∈ evs' → p.1 < x.size := fun hp => h3.lt (h30.2.1 _ hp).1
      refine ⟨evs', ⟨fun i d' h h' => ?_, fun p hp => ⟨K.old (lt hp) (h30.2.1 p hp).1, (h30.2.1 p hp).2⟩,
        h30.2.2.imp_of_mem fun {a b} _ hb h => (K.hb _ _ (lt hb)).mpr h⟩, fun h => ?_, fun h p hp => ?_⟩
      · rcases snoc_cases h3 h with ⟨-, h⟩ | ⟨rfl, rfl⟩
        · exact h30.1 _ _ h h'
        · rcases h' with h' | h' | h'
          · exact absurd (ha.ctx_eq.1.symm.trans h'.1) hdcase
          · rw [h'] at ha; exact ha.elim
          · rw [h'] at ha; exact ha.elim
      · obtain ⟨h33, h34, -, -⟩ := h31 h
        refine ⟨(h33.pays fun p hp => lt hp).1 (carries_snoc h3 hh ha hs ht hd), fun h2 p hp h35 => ?_,
          fun j c₀ hs2 s hpre => absurd hpre nopre', fun j c₀ hs2 s hpre => absurd hpre nopre'⟩
        obtain ⟨s, c₀, d', h36, h37, h38⟩ := h34 h2 p hp h35
        exact ⟨s, c₀, d', K.old (K.ltl h37 (lt hp)) h36, (K.hb _ _ (lt hp)).mpr h37,
          fun hh3 => h38 (K.symm.crashBetween (lt hp) hh3)⟩
      · have liveAt' : ∀ {i b g : Nat}, i < x.size → (∀ f, x.size ≤ f → (x.snoc c e).Ends f b g →
            f = i ∨ Hb (x.snoc c e) i f) → x.LiveAt i b g → (x.snoc c e).LiveAt i b g := by
          intro i b g hi he2 H
          obtain ⟨a, s, o, l, k, pu, h1k, h2k, h3k, h4k⟩ := H
          refine ⟨a, s, o, l, k, pu, K.created (K.ltl h2k hi) h1k, (K.hb _ _ hi).mpr h2k,
            fun hh3 => h3k (K.symm.crashBetween hi hh3), fun f h5k => ?_⟩
          rcases Nat.lt_or_ge f x.size with hfk | hfk
          · exact (h4k f (K.symm.ends hfk h5k)).imp_right (K.hb _ _ hfk).mpr
          · exact he2 f hfk h5k
        have hp' := lt hp
        have hpe := (h30.2.1 p hp).1
        have live : ∀ {h' : Handle}, x.Holds d h' p.1 → x.LiveAt p.1 h'.base h'.gen →
            (x.snoc c e).LiveAt p.1 h'.base h'.gen := by
          intro h' h1h h2h
          refine liveAt' hp' ?_ h2h
          intro f hfsize hends
          rcases hends with ⟨cf, hh', df, shp, hev, hb1, hg1, hrev⟩ | ⟨cf, hh', shp, hev, hb1, hg1⟩ |
            ⟨cf, hh', shp, hev, hb1, hg1⟩
          · rcases snoc_cases h3 hev with ⟨hflt, -⟩ | ⟨hfeq, -⟩
            · exact (Nat.not_lt.mpr hfsize hflt).elim
            · subst hfeq
              exact .inr (hf d p.1 h' h hp' h1h (.inl ⟨cf, hh', df, shp, hev, hb1, hg1, hrev⟩))
          · rcases snoc_cases h3 hev with ⟨hflt, -⟩ | ⟨-, hdeq⟩
            · exact (Nat.not_lt.mpr hfsize hflt).elim
            · rw [← hdeq] at ha; exact ha.elim
          · rcases snoc_cases h3 hev with ⟨hflt, -⟩ | ⟨-, hdeq⟩
            · exact (Nat.not_lt.mpr hfsize hflt).elim
            · rw [← hdeq] at ha; exact ha.elim
        rcases h32 h p hp with h35 | ⟨h', ev, h35, h36, h37, h38, hq, hqb, h39, h40, hv, h41⟩ |
          ⟨_, _, h35, -⟩ | h35 | h35 |
          ⟨b, s, g, o, l, kd, pu, hkd, h35, h36, hoff, h37, h38, h39, h40, h41, h42⟩ |
          ⟨_, _, _, _, _, _, _, _, -, h35, -⟩ | ⟨d', h', s, h35, h36, h37, h38, h39, h40⟩ |
          ⟨d', h', s, h35, h36, h37, h38, h39, h40⟩ | ⟨_, _, _, h35, -⟩ | h35 | ⟨_, h35⟩
        · exact .inl h35
        · refine .inr (.inl ⟨h', ev, h35, h36, h37, h38, hq, hqb, fun h => ?_, h40, hv, fun h => ?_⟩)
          · have h42 := h39 h
            refine K.readValue (fun w hw => ?_) h42
            exact Nat.lt_trans ((shared_reads_source h5 hs (hpe.trans (congrArg some h35)) hw).1.1) hp'
          · obtain ⟨h42, h43, h44, n, c', size, o, lb, k, pu, du, ly, shp, h45, h46, h47, h48⟩ := h41 h
            have up : ∀ {i}, i < p.1 → i < x.size := fun hup => Nat.lt_trans hup hp'
            refine ⟨h42.imp (K.holds hp') (K.staleBefore hp'), h43, ?_, n, c', size, o, lb, k, pu, du, ly, shp,
              ?_, fun h => K.staleBefore hp' (h46 h), h47,
              fun h => h48 fun h' => h (K.endedBefore (Nat.le_of_lt hp') h')⟩
            · rcases h44 with h44 | h44 | ⟨h44, r, c', h'', s, h49, h50, h51, h52, h53⟩
              · exact .inl fun r c' h'' s h1r h2r => h44 r c' h'' s h1r (K.symm.old (up h1r) h2r)
              · exact .inr (.inl (K.staleBefore hp' h44))
              · exact .inr (.inr ⟨h44, r, c', h'', s, h49, K.old (up h49) h50, h51, h52, fun f h1f h2f h3f =>
                  h53 f h1f h2f (K.symm.old (up h2f) h3f)⟩)
            · rcases h45 with h45 | ⟨ct, h45⟩
              · exact .inl (K.old (h3.lt h45) h45)
              · exact (simple h45).elim
        · exact (simple (hpe.trans (congrArg some h35))).elim
        · exact .inr (.inr (.inr (.inl h35)))
        · exact .inr (.inr (.inr (.inr (.inl h35))))
        · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨b, s, g, o, l, kd, pu, hkd, h35, h36, hoff, h37, h38, h39, h40,
            by rw [K.cellsAt (Nat.le_of_lt hp')]; exact h41, h42⟩)))))
        · exact (simple (hpe.trans (congrArg some h35))).elim
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d', h', s, h35, h36, h37, K.holds hp' h38,
            live h38 h39, h40⟩)))))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d', h', s, h35, h36, h37, K.holds hp' h38,
            live h38 h39, h40⟩))))))))
        · exact (simple (hpe.trans (congrArg some h35))).elim
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h35))))))))))
        · exact (simple (hpe.trans (congrArg some h35))).elim

end Gabbro.Core.Axiomatic
