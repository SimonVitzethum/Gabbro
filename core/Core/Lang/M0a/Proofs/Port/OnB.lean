module

public import Core.Lang.M0a.Proofs.Port.Build
public import Core.Lang.M0a.Proofs.Port.Kinds
public import Core.Trusted.Axiomatic.Behaviour

/-
  Every execution of machine B of the stage has one on other hardware of the same world, in which every context does the
  same (`port_execution`, `sameThreads_ported`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.Port

open Gabbro.Core.Ref Gabbro.Core.Axiomatic

theorem Told.fixed {r : Nat → Nat} {e e' : Ev} (h : Told r e e') (hh : e.ofHw = true) (s : Simple e) :
    e' = timed r 0 e := by
  cases h <;> first | rfl | cases hh

/-- An execution on one hardware choice gives one on the other. -/
theorem port_execution {x : Execution} {code : Code} {hw hw' : Hw} (W : SameWorld hw hw') (hf : hw.faults = false)
    (hi : ∀ pc i, code.instr pc = some i → TeamForm i) {outside device : Ctx → Bool} {clearance dom0 : Ctx → Nat}
    (hdev : ∀ c, device c = false) (hd : x.durRegion = none) (X : ExecutionOf code hw outside device clearance dom0 x) :
    ∃ y f g, Ported x y f g ∧ ExecutionOf code hw' outside device clearance dom0 y := by
  have B := ExecutionOfFrom.butTime X
  have ua : x.ua0 = fun _ => 0 := X.2.1
  have X' := X
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := X'
  have hs := simple_of W.here hf hi hdev B fun c ho => (h c).imp fun evs h => ⟨h.1, (h.2.1 ho).1⟩
  choose evs h1 h2 h3 using h
  have L : ∀ c, Listed x (evs c) := fun c => by
    refine ⟨fun p hp => ((h1 c).2.1 p hp).1, fun p hp => hs _ _ ((h1 c).2.1 p hp).1, fun p hp => ?_,
      (h1 c).2.2.imp fun h => B.wf.hbForward _ _ h⟩
    rcases ((h1 c).2.1 p hp).2 with h5 | h5 | h5
    · exact gone_of_ofHw h5.2
    · rw [h5]; rfl
    · rw [h5]; rfl
  choose R r1 r2 using fun c (ho : outside c = false) => thread_port W hi (newAt_mono x) (h2 c ho).1 (L c) 0 0
    fun _ _ => Nat.zero_le _
  obtain ⟨y, P, y1, y2, y3⟩ := exists_ported hs hd B.handoff B.wf
    (fun k U e => if h : outside e.ctx = false ∧ e.ofHw = false then R e.ctx h.1 k U e else timed (newAt x) 0 e)
    fun k e he hg U => by
      split
      · next h => exact r1 _ h.1 (k, e) ((h1 _).1 k e he (.inl ⟨rfl, h.2⟩)) U
      · exact told_timed _ _ (hs k e he) hg
  have follows : ∀ c (ho : outside c = false), ∀ p ∈ evs c,
      y.event (newAt x p.1) = some (R c ho p.1 (cut (newAt x p.1) y.uarchAt) p.2) := by
    intro c ho p hp
    have k1 := y3 _ _ ((L c).ev p hp) ((L c).stays p hp)
    rcases ((h1 c).2.1 p hp).2 with ⟨h5, h6⟩ | h5
    · subst h5
      rw [k1, dif_pos ⟨ho, h6⟩]
    · have hh : p.2.ofHw = true := by rcases h5 with h5 | h5 <;> rw [h5] <;> rfl
      rw [k1, dif_neg fun h => Bool.false_ne_true (h.2.symm.trans hh), (r1 c ho p hp _).fixed hh ((L c).simple p hp)]
  have thr : ∀ c, outside c = false → Thread y code hw' c (TCtl.init code c) ((evs c).map (put y (newAt x))) := by
    intro c ho
    have k1 := r2 c ho y _ P (follows c ho)
    rwa [ctlAt_none rfl, moved_restart (code := code) (c := c) (.inr rfl)] at k1
  have none' : ∀ {i e}, y.event i = some e → ¬ Simple e → False := fun h h' => h' (P.simple' _ _ h)
  have hcr : ∀ {i e}, (e = .crash ∨ ∃ l, e = .writeBack l) → y.event i = some e →
      hw'.crashes = true ∨ hw'.stableHw = false := by
    intro i e he h
    obtain ⟨e₀, k1, k2⟩ := P.of h
    have k3 := B.allowed _ _ k1
    rw [← W.crashes]
    rcases he with rfl | ⟨l, rfl⟩ <;> cases k2 <;>
      exact k3.imp_right fun h => nomatch h.symm.trans W.here.stable
  refine ⟨y, _, _, P, y1.trans B.img, y2.trans ua, P.wellFormed, P.dom.trans B.dom, P.runtime B.runtime,
    fun i l v h => (none' h id).elim, fun i l v h => (none' h id).elim, fun i l v h => (none' h id).elim,
    fun i c pc r v b n h => (none' h id).elim, fun i c r v h => (none' h id).elim,
    fun i a b s h => (none' h id).elim, fun i l v h => (none' h id).elim, fun i l v h => (none' h id).elim,
    fun i c pc n h => (none' h id).elim, fun i h => (none' h id).elim, fun i h => (none' h id).elim,
    fun i k v h => (none' h id).elim, fun i h => hcr (.inl rfl) h, fun i h => (none' h id).elim,
    fun _ => P.mca (B.mca W.here.mca), fun i cell w h => ?_, fun i l h => hcr (.inr ⟨l, rfl⟩) h, fun i c d h => ?_,
    fun i d h => (none' h id).elim, fun i l h => (none' h id).elim, fun i a e v h => (none' h id).elim,
    fun i a e h => (none' h id).elim, fun c => ⟨_, P.eventsOf (h1 c), fun ho => ⟨thr c ho, fun hc p' hp' hn => ?_,
      fun j c₀ l shp h => (none' h id).elim, fun j c₀ l shp h => (none' h id).elim⟩, fun ho p' hp' => ?_⟩, P.handy⟩
  · obtain ⟨_, _, h⟩ := P.of h
    cases h
  · obtain ⟨_, _, h⟩ := P.of h
    cases h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    obtain ⟨e', k1, k2⟩ := P.into ((L c).ev p hp) ((L c).stays p hp)
    have k3 : put y (newAt x) p = (newAt x p.1, e') := by rw [put, k1]; rfl
    rw [k3] at hn
    obtain ⟨s, c₀, d, k4, k5, k6⟩ := (h2 c ho).2.1 hc p hp ⟨fun h => (k2.crash_iff.mpr (.inl h)).elim hn.1 hn.2,
      fun h => (k2.crash_iff.mpr (.inr h)).elim hn.1 hn.2⟩
    obtain ⟨k7, k8⟩ := P.same_to k4 rfl
    have k9 : oldAt x (newAt x p.1) = p.1 := (L c).back P hp
    rw [k3]
    exact ⟨newAt x s, c₀, d, k7, P.hb_iff.mpr (by rw [k8, k9]; exact k5), fun h => k6 (by
      have := P.crashBetween.mp h
      rwa [k8, k9] at this)⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    have k1 := y3 _ _ ((L c).ev p hp) ((L c).stays p hp)
    rw [dif_neg] at k1
    · have k2 : put y (newAt x) p = (newAt x p.1, timed (newAt x) 0 p.2) := by rw [put, k1]; rfl
      rw [k2]
      have k3 : OutsideAct x hw outside device clearance dom0 c (oldAt x (newAt x p.1), p.2) := by
        rw [(L c).back P hp]
        exact h3 c ho p hp
      exact P.outsideAct W ((L c).simple p hp) k3
    · rintro ⟨k4, k5⟩
      rcases ((h1 c).2.1 p hp).2 with ⟨h5, -⟩ | h5 | h5
      · rw [h5, ho] at k4; cases k4
      · rw [h5] at k5; cases k5
      · rw [h5] at k5; cases k5

/-- Every context does the same in both. -/
theorem sameThreads_ported {x y : Execution} {f g : Nat → Nat} (P : Ported x y f g) : SameThreads Ev.untimed x y := by
  intro c es
  constructor
  · rintro ⟨is, h1, h2, h3⟩
    have hb : ∀ i ∈ is, ∃ e e', x.event i = some e ∧ g (f i) = i ∧ y.event (f i) = some e' ∧ Told f e e' ∧ e.ctx = c ∧
        e.ofHw = false ∧ e.timing = false := by
      intro i hi
      obtain ⟨e, k1, k2, k3, k4⟩ := (h2 i).mp hi
      obtain ⟨e', k5, k6⟩ := P.into k1 (gone_of_ofHw k3)
      exact ⟨e, e', k1, P.back k1 (gone_of_ofHw k3), k5, k6, k2, k3, k4⟩
    refine ⟨is.map f, List.pairwise_map.mpr (h1.imp_of_mem fun {a b} ha hb' h => ?_), fun n => ⟨fun hn => ?_, ?_⟩, ?_⟩
    · obtain ⟨_, _, _, k1, -⟩ := hb a ha
      obtain ⟨_, _, _, k2, -⟩ := hb b hb'
      rw [P.po, k1, k2]
      exact h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
      obtain ⟨e, e', -, -, k1, k2, k3, k4, k5⟩ := hb i hi
      exact ⟨e', k1, k2.ctx.trans k3, k2.ofHw.trans k4, k2.timing.trans k5⟩
    · rintro ⟨e', k1, k2, k3, k4⟩
      obtain ⟨e, k5, k6⟩ := P.of k1
      exact List.mem_map.mpr ⟨g n, (h2 _).mpr ⟨e, k5, k6.ctx.symm.trans k2, k6.ofHw.symm.trans k3,
        k6.timing.symm.trans k4⟩, P.fg n⟩
    · rw [← h3, List.map_map]
      refine List.map_congr_left fun i hi => ?_
      obtain ⟨e, e', k0, -, k1, k2, -, -, k5⟩ := hb i hi
      show (y.event (f i)).map _ = _
      rw [k0, k1]
      exact congrArg some (k2.untimed k5)
  · rintro ⟨is, h1, h2, h3⟩
    refine ⟨is.map g, List.pairwise_map.mpr (h1.imp fun h => (P.po _ _).mp h), fun n => ⟨fun hn => ?_, ?_⟩, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
      obtain ⟨e', k1, k2, k3, k4⟩ := (h2 i).mp hi
      obtain ⟨e, k5, k6⟩ := P.of k1
      exact ⟨e, k5, k6.ctx.symm.trans k2, k6.ofHw.symm.trans k3, k6.timing.symm.trans k4⟩
    · rintro ⟨e, k1, k2, k3, k4⟩
      obtain ⟨e', k5, k6⟩ := P.into k1 (gone_of_ofHw k3)
      exact List.mem_map.mpr ⟨f n, (h2 _).mpr ⟨e', k5, k6.ctx.trans k2, k6.ofHw.trans k3, k6.timing.trans k4⟩,
        P.back k1 (gone_of_ofHw k3)⟩
    · rw [← h3, List.map_map]
      refine List.map_congr_left fun i hi => ?_
      obtain ⟨e', k1, -, -, k4⟩ := (h2 i).mp hi
      obtain ⟨e, k5, k6⟩ := P.of k1
      show (x.event (g i)).map _ = _
      rw [k5, k1]
      exact congrArg some (k6.untimed (k6.timing.symm.trans k4)).symm

end Gabbro.Core.Lang.M0a.Port
