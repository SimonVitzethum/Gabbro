module

public import Core.Trusted.Proofs.Ideal.MoveB.ButTime

/-
  Two neighbours of an execution of B exchanged give an execution of B again, but for time (`Exchanged.butTime`): the
  second is a quiet event of a context of the program, the first an event of somebody else, and neither changes what the
  other reads.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

theorem read_before {x : Execution} (hr : ReadsFromReal x) {j w : Nat} {h : Handle} {e : Event} {a : Option Nat}
    {d : Nat} (h1 : x.event j = some (.access h e a d)) (h2 : e.rf = some w) : w < j := by
  rcases hr _ _ _ _ _ _ h1 h2 with ⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, h, _⟩ <;> exact h

theorem Ev.allowed_recite {hw : Hw} {outside : Ctx → Bool} (g : Nat → Nat) {e : Ev} (h : e.Allowed hw outside) :
    (e.recite g).Allowed hw outside := by cases e <;> exact h

namespace Exchanged

variable {x y : Execution} {f : Nat → Nat} {m o : Nat} {c : Ctx}

/-- No revoke of a handle came before, or its translation is still cached. -/
theorem unrevoked (K : Exchanged x y f m o c) {hw : Hw} {d : Ctx} {h : Handle} {i : Nat} (hi : i ≠ m)
    (H : (∀ r c' h' shp, r < i → x.event r = some (.revoke c' h' shp) → ¬ (h'.base = h.base ∧ h'.gen = h.gen)) ∨
      x.StaleBefore hw d h i ∨ (hw.iommuFlushOnRevoke = false ∧ ∃ r c' h' shp, r < i ∧
        x.event r = some (.revoke c' h' shp) ∧ h'.base = h.base ∧ h'.gen = h.gen ∧
        ∀ f, r < f → f < i → x.event f ≠ some (.flushDev d h.base h.gen))) :
    (∀ r c' h' shp, r < f i → y.event r = some (.revoke c' h' shp) → ¬ (h'.base = h.base ∧ h'.gen = h.gen)) ∨
      y.StaleBefore hw d h (f i) ∨ (hw.iommuFlushOnRevoke = false ∧ ∃ r c' h' shp, r < f i ∧
        y.event r = some (.revoke c' h' shp) ∧ h'.base = h.base ∧ h'.gen = h.gen ∧
        ∀ k, r < k → k < f i → y.event k ≠ some (.flushDev d h.base h.gen)) := by
  have L := K.level
  refine H.imp (fun H r c' h' shp h1 h2 => ?_) (Or.imp (L.staleBefore hi) fun ⟨h1, r, c', h', shp, h2, h3, h4, h5, h6⟩
      =>
    ⟨h1, f r, c', h', shp, (L.lt_iff (L.ne h3 rfl) hi).mpr h2, L.same rfl h3, h4, h5, fun k h7 h8 h9 => ?_⟩)
  · obtain ⟨h3, h4⟩ := K.back h2 rfl rfl
    rw [← K.inv r] at h1
    exact H _ _ _ _ ((L.lt_iff h4 hi).mp h1) h3
  · obtain ⟨k1, k2⟩ := K.back h9 rfl rfl
    obtain ⟨k3, k4⟩ := K.between (L.ne h3 rfl) hi k2 h7 h8
    exact h6 _ k3 k4 k1

theorem outsideAct (K : Exchanged x y f m o c) (hr : ReadsFromReal x) {hw : Hw} {outside device : Ctx → Bool}
    {clearance dom0 : Ctx → Nat} {d : Ctx} {p : Nat × Ev} (hp : x.event p.1 = some p.2) (hm : p.1 ≠ m)
    (H : OutsideAct x hw outside device clearance dom0 d p) :
    OutsideAct y hw outside device clearance dom0 d (moved f p) := by
  have L := K.level
  obtain ⟨i, e⟩ := p
  dsimp only at hp hm
  rcases H with ⟨msg, h⟩ | ⟨h, ev, h1, h2, h3, h4, hp0, hb0, h5, h6, hv, h7⟩ |
    ⟨h, ev, h1, h2, h3, h4, h5, hp0, hb0, h7⟩ | h | h |
    ⟨b, s, g, ow, l, kd, pu, h0, h1, h2, ho, h3, h4, h5, h6, h7, h8⟩ | 
    ⟨b, s, g, ow, l, kd, pu, ct, h0, h1, h2, h3, ho, h4, hv, h5, h6, h7, h8,
        h9, h10⟩ |
    ⟨b, h, shp, h1, h2, h3, h4, h5, h6⟩ | ⟨b, h, shp, h1, h2, h3, h4, h5, h6⟩ | ⟨c', hs, shp, h1, h2, h3, h4, h5⟩ |
    ⟨l, g, h⟩ | ⟨b, h⟩
  · cases h; exact Or.inl ⟨msg, rfl⟩
  · cases h1
    refine Or.inr (Or.inl ⟨h, _, rfl, h2, h3, h4, hp0, ⟨congrArg (Option.map _) hb0.1, hb0.2⟩, fun hk => L.readValue
        (fun w hw =>
        read_before hr hp hw) (h5 hk), h6,
      hv, fun hc => ?_⟩)
    obtain ⟨a1, a2, a3, n, c', size, ow, lb, k, pu, du, ly, shp, a4, a5, a6, a7⟩ := h7 hc
    exact ⟨a1.imp (L.holds hm) (L.staleBefore hm), a2, K.unrevoked hm a3, f n, c', size, ow, lb, k, pu, du, ly, shp,
      a4.imp (K.same rfl) (fun ⟨ct, h⟩ => ⟨ct, K.same rfl h⟩), fun h => L.staleBefore hm (a5 h), a6,
      fun h => a7 fun h' => h (L.ended hm h')⟩
  · cases h1
    refine Or.inr (Or.inr (Or.inl ⟨h, ev, rfl, h2, h3, h4, h5, hp0, hb0, fun hc => ?_⟩))
    obtain ⟨a1, a2, a3, n, c', size, ow, lb, k, pu, du, ly, shp, a4, a5, a6, a7⟩ := h7 hc
    exact ⟨a1.imp (L.holds hm) (L.staleBefore hm), a2, K.unrevoked hm a3, f n, c', size, ow, lb, k, pu, du, ly, shp,
      a4.imp (K.same rfl) (fun ⟨ct, h⟩ => ⟨ct, K.same rfl h⟩), fun h => L.staleBefore hm (a5 h), a6,
      fun h => a7 fun h' => h (L.ended hm h')⟩
  · cases h; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · cases h1
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, s, g, ow, l, kd, pu, h0, rfl, ?_, ho, h3, h4, h5, h6, ?_,
        h8⟩)))))
    · rw [L.dur]; exact h2
    · show g = ((y.cellsAt (f i) b).elim 0 fun c => c.2.1 + 1); rw [L.cells hm]; exact h7
  · cases h1
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, s, g, ow, l, kd, pu, ct, h0, rfl, h2, h3, ho, ?_,
        hv,
        h5, h6, h7,
      h8, ?_, h10⟩))))))
    · rw [L.dur]; exact h4
    · show g = ((y.cellsAt (f i) b).elim 0 fun c => c.2.1 + 1); rw [L.cells hm]; exact h9
  · cases h1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, h, shp, rfl, h2, h3, L.holds hm h4,
      L.liveAt hm h5, h6⟩)))))))
  · cases h1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, h, shp, rfl, h2, h3,
      L.holds hm h4, L.liveAt hm h5, h6⟩))))))))
  · cases h1
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c', hs, shp, rfl, h2,
      L.startedAt hm h3, h4.trans (L.held c' hm).symm, h5.imp (fun ⟨h6, h7⟩ => ⟨h6, ?_⟩) id⟩)))))))))
    show shp = joinLabel ((y.heldList c' (f i)).foldl (fun a h => joinLabel a (y.createdLabelAt h (f i))) 0) _
    have hc : (fun a h => joinLabel a (y.createdLabelAt h (f i))) = fun a h => joinLabel a (x.createdLabelAt h i) := by
      funext a h; rw [L.created_label h hm]
    rw [L.held c' hm, hc]
    exact h7
  · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, g,
      rfl⟩))))))))))
  · cases h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b,
      rfl⟩))))))))))

/-- The events of a context, moved, are its events, in the order of happens-before. -/
theorem eventsOf (K : Exchanged x y f m o c) {d : Ctx} {evs : List (Nat × Ev)} (h : x.EventsOf d evs) :
    y.EventsOf d (evs.map (moved f)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i e he hc => ?_, fun p hp => ?_, ?_⟩
  · obtain ⟨e', g, h4, h5, h6, h7⟩ := K.from_ he
    have h8 := K.some_ h4
    rw [K.inv, he] at h8
    refine List.mem_map.mpr ⟨(f i, e'), h1 _ _ h4 ?_, ?_⟩
    · rcases hc with ⟨h9, h10⟩ | rfl | rfl
      · exact Or.inl ⟨h5.trans h9, h6.trans h10⟩
      · exact Or.inr (Or.inl (Ev.recite_eq h7.symm rfl))
      · exact Or.inr (Or.inr (Ev.recite_eq h7.symm rfl))
    · exact Prod.ext (K.inv i) (Option.some.inj h8).symm
  · obtain ⟨p', h4, rfl⟩ := List.mem_map.mp hp
    obtain ⟨h5, h6⟩ := h2 p' h4
    exact ⟨K.some_ h5, h6.imp (fun ⟨h7, h8⟩ => ⟨(Ev.recite_ctx _ _).trans h7, (Ev.recite_ofHw _ _).trans h8⟩)
      (Or.imp (fun h => by show Ev.recite _ p'.2 = _; rw [h]; rfl) fun h => by show Ev.recite _ p'.2 = _; rw [h]; rfl)⟩
  · refine List.pairwise_map.mpr (h3.imp_of_mem fun {p q} hp hq h4 => ?_)
    show Hb y (f p.1) (f q.1)
    by_cases hq' : q.1 = m
    · obtain ⟨h5, h6⟩ := h2 p hp
      obtain ⟨h7, h8⟩ := h2 q hq
      have h9 := K.wf.hbForward _ _ h4
      have quiet : ¬ (q.2 = .crash ∨ q.2 = .crashWarm) := fun h => by
        have := K.still_at h7 hq'
        rcases h with h | h <;> rw [h] at this <;> cases this
      rcases h8 with h8 | h8
      · rcases h6 with h6 | h6
        · refine .po ((K.po _ _).mpr ((K.wf.poTotal _ _ _ _ (Nat.ne_of_lt h9) h5 h7 (h6.1.trans h8.1.symm) h6.2
            h8.2).resolve_right fun h => ?_))
          exact Nat.lt_asymm h9 (K.wf.hbForward _ _ (.po h))
        · exact K.crash_keeps (h6.imp (fun h => by rw [h5, h]) fun h => by rw [h5, h]) ⟨_, h7⟩ h9
      · exact (quiet h8).elim
    · exact K.hb_fwd hq' h4

end Exchanged

namespace Exchanged

variable {x y : Execution} {f : Nat → Nat} {m o : Nat} {c : Ctx}

/-- A crash before the exchange is no neighbour. -/
theorem crash_place (K : Exchanged x y f m o c) {k : Nat} (h : Fell x k) : k ≠ m ∧ k ≠ o :=
  ⟨(K.level.fell h).2, fun h1 => h.elim (fun h => K.noCrash.1 (h1 ▸ h)) fun h => K.noCrash.2 (h1 ▸ h)⟩

theorem contextAct (K : Exchanged x y f m o c) (P : Passing x m o) (hs : StartsOnce x) {code : Code} {hw : Hw}
    {t : TCtl} {d : Ctx} {evs : List (Nat × Ev)} (ht : ∀ r, t.msg r = none) (he : x.EventsOf d evs)
    (H : ContextAct x code hw t d evs) : ContextAct y code hw t d (evs.map (moved f)) := by
  have L := K.level
  obtain ⟨hmo, hfm, hfo, hf⟩ := K.places
  obtain ⟨h1, h2, h3, h4⟩ := H
  -- the quiet event is one of its own context only
  have own : ∀ p ∈ evs, p.1 = m → d = c := fun p hp h => by
    obtain ⟨h5, h6⟩ := he.2.1 p hp
    obtain ⟨q, h7, h8, h9⟩ := K.quiet
    rw [h, h7] at h5
    have h10 : q = p.2 := Option.some.inj h5
    rcases h6 with h6 | h6 | h6
    · rw [← h6.1, ← h10, h9]
    · rw [h10, h6] at h8; cases h8
    · rw [h10, h6] at h8; cases h8
  -- the neighbour is no event of the context of the quiet one
  have apart : ∀ p ∈ evs, p.1 = o → d ≠ c := fun p hp h hd => by
    obtain ⟨h5, h6⟩ := he.2.1 p hp
    rw [h] at h5
    rcases h6 with h6 | h6 | h6
    · have := K.loose.other _ h5 (h6.1.trans hd)
      rw [h6.2] at this; cases this
    · exact K.noCrash.1 (h5.trans (congrArg some h6))
    · exact K.noCrash.2 (h5.trans (congrArg some h6))
  have out : ∀ {j c₀ hs shp p}, x.event j = some (.preempt c₀ d hs shp) → p ∈ evs → (f j < f p.1 ↔ j < p.1) ∧
      (f p.1 < f j ↔ p.1 < j) := fun {j c₀ hs shp p} h5 hp => by
    have hj : j ≠ m := L.ne h5 rfl
    have h6 : ¬ (j = o ∧ p.1 = m) := fun ⟨h7, h8⟩ => by
      rw [h7, own p hp h8] at h5
      exact K.loose.goes _ _ _ h5
    exact ⟨K.lt _ _ (fun h => hj h.1) h6, K.lt _ _ (fun h => h6 ⟨h.2, h.1⟩) fun h => hj h.2⟩
  have same : ∀ (g : Nat → Nat) {e e' : Ev}, e.refers = false → e' = e → e'.recite g = e := fun g _ _ h h' => by
    rw [h']; exact Ev.recite_plain g h
  refine ⟨?_, fun h0 p hp hn => ?_, fun j c₀ hs' shp h5 p hp h6 => ?_, fun j c₀ hs' shp h5 p hp h6 h7 => ?_⟩
  · have h5 := K.thread P hs h1 fun p hp => (he.2.1 p hp).1
    have h6 : t.recite f = t := by
      have h7 : (fun r => (t.msg r).map fun p => (f p.1, p.2)) = t.msg := funext fun r => by rw [ht]; rfl
      show ({ t with msg := _ } : TCtl) = t
      rw [h7]
    rwa [h6] at h5
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
    obtain ⟨s, c₀, d', k1, k2, k3⟩ := h2 h0 p hp' ⟨fun h => hn.1 (same _ rfl h), fun h => hn.2 (same _ rfl h)⟩
    refine ⟨f s, c₀, d', K.same rfl k1, ?_, fun h => k3 (K.crashBetween_back h)⟩
    show Hb y (f s) (f p.1)
    by_cases h5 : p.1 = m
    · obtain ⟨h6, h7⟩ := he.2.1 p hp'
      have h8 : p.2.ctx = d ∧ p.2.ofHw = false := h7.resolve_right fun h => h.elim (fun h => hn.1 (same _ rfl h))
        fun h => hn.2 (same _ rfl h)
      have h9 := K.wf.hbForward _ _ k2
      have hso : s ≠ o := fun h => by
        rw [h, own p hp' h5] at k1
        exact K.loose.begun _ _ k1
      refine .sw (Or.inr (Or.inr (Or.inl ⟨c₀, d, d', _, K.lt_of (fun h => hso h.1) h9, K.same rfl k1, K.some_ h6,
        (Ev.recite_ctx _ _).trans h8.1, (Ev.recite_ofHw _ _).trans h8.2⟩)))
    · exact K.hb_fwd h5 k2
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
    obtain ⟨k1, k2⟩ := K.back h5 rfl rfl
    rw [← K.inv j] at h6
    refine (h3 _ _ _ _ k1 p hp' ((out k1 hp').1.mp h6)).imp (fun ⟨a, h⟩ => ⟨a, same _ rfl h⟩) (Or.imp (same _ rfl)
      (Or.imp (same _ rfl) (Or.imp (fun ⟨k, k3, k4, k5⟩ => ?_) (Or.imp (fun ⟨a, b, h⟩ => ⟨a, b, same _ rfl h⟩)
        (same _ rfl)))))
    obtain ⟨k6, k7⟩ := K.crash_place k5
    have k8 := K.lt_of (fun h => k6 h.2) k3
    rw [K.inv] at k8
    exact ⟨f k, k8, K.lt_of (fun h => k7 h.1) k4, (L.fell k5).1⟩
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
    obtain ⟨k1, k2⟩ := K.back h5 rfl rfl
    have h6' : f p.1 < f (f j) := by rw [K.inv]; exact h6
    refine (h4 _ _ _ _ k1 p hp' ((out k1 hp').2.mp h6') fun q hq k3 k4 => ?_).imp (fun ⟨a, h⟩ => ⟨a, same _ rfl h⟩)
      (Or.imp (same _ rfl) (Or.imp (same _ rfl) (Or.imp (fun ⟨a, b, h⟩ => ⟨a, b, same _ rfl h⟩)
        (Or.imp (fun ⟨a, b, c, d, e, g, h⟩ => ⟨a, b, c, d, e, g, same _ rfl h⟩)
          (Or.imp (fun ⟨a, b, c, d, h⟩ => ⟨a, b, c, d, same _ rfl h⟩)
            (Or.imp (fun ⟨a, b, c, d, e, h⟩ => ⟨a, b, c, d, e, same _ rfl h⟩)
              (Or.imp (same _ rfl) fun ⟨a, b, h⟩ => ⟨a, b, same _ rfl h⟩)))))))
    have k5 : f p.1 < f q.1 := K.lt_of (fun ⟨h, h'⟩ => apart p hp' h (own q hq h')) k3
    have k6 : f q.1 < j := by
      have := (out k1 hq).2.mpr k4
      rw [K.inv] at this
      exact this
    obtain ⟨a, k7⟩ := h7 _ (List.mem_map_of_mem hq) k5 k6
    exact ⟨a, Ev.recite_eq k7 rfl⟩

/-- **Two neighbours exchanged.** An execution but for time stays one when a quiet event of a context of the program
    passes the event before it, which is an event of somebody else that changes nothing the quiet one reads and reads
    nothing the quiet one changes. Torn device writes (without rows 11 and 16) are left out. -/
theorem butTime (K : Exchanged x y f m o c) (P : Passing x m o) (hs : StartsOnce x) {code : Code} {hw : Hw}
    {outside device : Ctx → Bool} {clearance dom0 : Ctx → Nat} {t0 : Ctx → TCtl} {img : Nat → Nat}
    (hc : outside c = false) (ht : ∀ d r, (t0 d).msg r = none)
    (hrow : hw.dmaCoherent = true ∨ hw.persistAtomic8 = true)
    (E : ExecutionButTime code hw outside device clearance dom0 t0 img x) :
    ExecutionButTime code hw outside device clearance dom0 t0 img y := by
  have L := K.level
  have hr := E.runtime.readsFrom
  refine ⟨K.img.trans E.img, K.wellFormed, K.dom0.trans E.dom, K.runtime E.runtime, fun i e he => ?_, fun i l v h => ?_,
    fun h => K.mca hr (E.mca h), fun i l h => ?_, fun i h e v h1 => ?_, fun d => ?_, K.handy⟩
  · obtain ⟨e', g, h1, -, -, h2⟩ := K.from_ he
    rw [h2]
    exact Ev.allowed_recite g (E.allowed _ _ h1)
  · obtain ⟨h2, h3⟩ := K.back h rfl rfl
    refine (E.written _ _ _ h2).imp_right (And.imp_right ?_)
    rintro ⟨a, c', b, s, g, o', lb, p, d, ly, sh, h4, h5, h6, h7⟩
    have h8 : a ≠ m := h7.elim (fun h => K.ne h rfl) fun ⟨_, h⟩ => K.ne h rfl
    refine ⟨f a, c', b, s, g, o', lb, p, d, ly, sh, ?_, h5, h6, h7.imp (fun h => K.some_ h) fun ⟨t, h⟩ =>
      ⟨t, K.some_ h⟩⟩
    have h9 := (K.lt_iff h8 h3).mpr h4
    rwa [K.inv] at h9
  · obtain ⟨h1, h2⟩ := K.back h rfl rfl
    obtain ⟨w, hh, e, h3⟩ := E.drains _ _ h1
    have h4 := K.newest h2 h3
    rw [K.inv] at h4
    exact ⟨f w, hh, e, h4⟩
  · obtain ⟨h2, h3⟩ := K.back h1 rfl rfl
    obtain ⟨h4, ⟨w, h5⟩, h6, h7, h8, h9, -⟩ := E.lands _ _ _ _ h2
    have h10 := K.pending h3 h5
    rw [K.inv] at h10
    have h11 : hw.persistAtomic8 = true := hrow.resolve_left fun h => by rw [h] at h4; cases h4
    exact ⟨h4, ⟨f w, h10⟩, h6, h7, h8, h9, fun h => by rw [h] at h11; cases h11⟩
  · obtain ⟨evs, h1, h2, h3⟩ := E.contexts d
    refine ⟨_, K.eventsOf h1, fun h => K.contextAct P hs (ht d) h1 (h2 h), fun h p hp => ?_⟩
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
    refine K.outsideAct hr (h1.2.1 p hp').1 (fun h4 => ?_) (h3 h p hp')
    obtain ⟨h5, h6⟩ := h1.2.1 p hp'
    obtain ⟨q, h7, h8, h9⟩ := K.quiet
    rw [h4, h7] at h5
    have h10 : q = p.2 := Option.some.inj h5
    rcases h6 with h6 | h6 | h6
    · rw [← h6.1, ← h10, h9, hc] at h; cases h
    · rw [h10, h6] at h8; cases h8
    · rw [h10, h6] at h8; cases h8

end Exchanged

end Gabbro.Core.Axiomatic
