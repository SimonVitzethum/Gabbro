module

public import Core.Trusted.Proofs.Memory.Order.Parts
public import Core.Lang.M0a.Proofs.Port.Cells

/-
  An execution at another time is well formed, has the runtime of the language and is as multi-copy atomic as the first.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.Port

open Gabbro.Core.Ref Gabbro.Core.Axiomatic

namespace Ported

variable {x y : Execution} {f g : Nat → Nat} (P : Ported x y f g)
include P

theorem at_end : g (f x.size) = x.size := by
  refine P.gf _ fun e he => ?_
  have h := (P.wf.domain x.size).mp (by rw [he]; rfl)
  exact (Nat.lt_irrefl _ h).elim

theorem apart {i j : Nat} (h : i ≠ j) : g i ≠ g j := fun h' => h (by rw [← P.fg i, h', P.fg])

theorem below {i : Nat} : i < y.size ↔ g i < x.size := by rw [P.size, P.lt_right P.at_end]

theorem there {i : Nat} : (y.event i).isSome = true ↔ (x.event (g i)).isSome = true := by
  rcases P.ev i with ⟨h1, h2⟩ | ⟨e, e', h1, h2, -⟩ <;> rw [h1, h2]
  exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem wellFormed : y.WellFormed where
  domain i := by rw [P.there, P.wf.domain, P.below]
  poSameCtx i j e1 e2 h h1 h2 := by
    obtain ⟨_, h3, h4⟩ := P.of h1
    obtain ⟨_, h5, h6⟩ := P.of h2
    rw [h4.ctx, h6.ctx]
    exact P.wf.poSameCtx _ _ _ _ ((P.po _ _).mp h) h3 h5
  poIrrefl i h := P.wf.poIrrefl _ ((P.po _ _).mp h)
  poTrans i j k h h' := (P.po _ _).mpr (P.wf.poTrans _ _ _ ((P.po _ _).mp h) ((P.po _ _).mp h'))
  poTotal i j e1 e2 h h1 h2 h3 h4 h5 := by
    obtain ⟨_, k1, k2⟩ := P.of h1
    obtain ⟨_, k3, k4⟩ := P.of h2
    rw [k2.ctx, k4.ctx] at h3
    rw [k2.ofHw] at h4
    rw [k4.ofHw] at h5
    exact (P.wf.poTotal _ _ _ _ (fun h' => h (by rw [← P.fg i, h', P.fg])) k1 k3 h3 h4 h5).imp (P.po _ _).mpr
      (P.po _ _).mpr
  poProgram i j e1 e2 h h1 h2 := by
    obtain ⟨_, k1, k2⟩ := P.of h1
    obtain ⟨_, k3, k4⟩ := P.of h2
    rw [k2.ofHw, k4.ofHw]
    exact P.wf.poProgram _ _ _ _ ((P.po _ _).mp h) k1 k3
  handoffShape i j h := by
    rw [P.handy] at h
    rcases h.2 with ⟨c, c', l, r, h1, h2, -⟩ | ⟨c, d, h, a, shp, e, h1, h2, h3⟩ | h1 | ⟨c, d, h, shp, e, h1, h2, h3⟩ |
      ⟨c, h, d, sz, a₀, shp, c2, b₀, s, gn, o, l, k, p, du, ly, h1, -, -, shp2, h5, -⟩ | h1 | h1 | ⟨c, c', l, h1, h2⟩
    · exact .inl ⟨c, c', l, r, h1, h2⟩
    · exact .inr (.inl ⟨c, d, h, a, shp, e, h1, h2, h3⟩)
    · exact .inr (.inr (.inl h1))
    · exact .inr (.inr (.inr (.inl ⟨c, d, h, shp, e, h1, h2, h3⟩)))
    · refine .inr (.inr (.inr (.inr (.inl ⟨⟨c, h, d, shp, h1⟩, ?_⟩))))
      rcases h5 with h5 | ⟨ct, h5⟩
      · exact ⟨c2, b₀, s, gn, o, l, k, p, du, ly, shp2, .inl h5⟩
      · exact (P.simple' _ _ h5).elim
    · exact .inr (.inr (.inr (.inr (.inr (.inl h1)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h1))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨c, c', l, h1, h2⟩))))))
  crashIn k i h h' := P.hb_iff.mpr (P.wf.crashIn _ _ (P.crash_of h) ((P.mono _ _).mpr h'))
  crashOut k j h h1 h' := by
    refine P.hb_iff.mpr (P.wf.crashOut _ _ (P.crash_of h) ?_ ((P.mono _ _).mpr h'))
    obtain ⟨e, h2⟩ := h1
    obtain ⟨e', h3, -⟩ := P.of h2
    exact ⟨e', h3⟩
  hbForward i j h := (P.mono _ _).mp (P.wf.hbForward _ _ (P.hb_of h))
  poIn i j h := by
    have := P.wf.poIn _ _ ((P.po _ _).mp h)
    exact ⟨P.below.mpr this.1, P.below.mpr this.2⟩

/-- A read of the second execution is one of the first, from the same source. -/
theorem read {j : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat} (h1 : y.event j = some (.access h e a d)) :
    ∃ e₀ d₀, x.event (g j) = some (.access h e₀ none d₀) ∧ a = none ∧ e = { e₀ with rf := e₀.rf.map f } := by
  obtain ⟨_, h2, h3⟩ := P.of h1
  cases h3
  exact ⟨_, _, h2, rfl, rfl⟩

theorem overwritten {w l j : Nat} (hw : g (f w) = w)
    (h : ∀ u, x.Updates u l → Hb x w u → Hb x u (g j) → ¬ x.SurelySurvives u l (g j)) :
    ∀ u, y.Updates u l → Hb y (f w) u → Hb y u j → ¬ y.SurelySurvives u l j := fun u h1 h2 h3 h4 => by
  have h2 := P.hb_of h2
  rw [hw] at h2
  exact h _ (P.updates_of h1) h2 (P.hb_of h3) (P.surely_of h4)

theorem unwritten {l j : Nat} (h : ∀ u, x.Updates u l → Hb x u (g j) → ¬ x.SurelySurvives u l (g j)) :
    ∀ u, y.Updates u l → Hb y u j → ¬ y.SurelySurvives u l j := fun _ h1 h3 h4 =>
  h _ (P.updates_of h1) (P.hb_of h3) (P.surely_of h4)

omit P in
/-- Every access of the stage covers its whole word. -/
theorem meets {z : Execution} (hs : ∀ k e, z.event k = some e → Simple e) {j : Nat} {h : Handle} {e : Event}
    {a : Option Nat} {d : Nat} (h1 : z.event j = some (.access h e a d)) (u : Nat) : z.Meets u e.part :=
  fun _ _ _ _ h2 => by rw [(hs _ _ h1).2.2.2.2.1, (hs _ _ h2).2.2.2.2.1]; rfl

theorem readsFrom (R : ReadsFromReal x) : ReadsFromReal y := by
  intro j h e a d i h1 h2
  obtain ⟨e₀, d₀, h3, rfl, rfl⟩ := P.read h1
  obtain ⟨w, h4, rfl⟩ := Option.map_eq_some_iff.mp h2
  have away : ∀ {w}, g (f w) = w → w < g j → ¬ Hb x (g j) w → f w < j ∧ ¬ Hb y j (f w) := fun h5 h6 h7 =>
    ⟨(P.lt_left h5).mpr h6, fun h8 => h7 (by have := P.hb_of h8; rwa [h5] at this)⟩
  rcases R _ _ _ _ _ _ h3 h4 with ⟨h', e', a', d', k1, k2, k3, km, k4, k5, k6⟩ | ⟨k1, k4, k5, k6⟩ | ⟨_, k, _⟩ |
    ⟨_, _, _, _, k, _⟩ | ⟨_, _, _, _, k, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, k, _⟩ |
    ⟨⟨_, _, _, _, _, _, _, _, _, _, k, _⟩, _⟩
  · obtain ⟨_, k7, k8⟩ := P.into k1 rfl
    cases k8
    obtain ⟨k9, k10⟩ := away (P.back k1 rfl) k4 k5
    exact .inl ⟨h', _, _, _, k7, k2, k3, km, k9, k10, k6⟩
  · obtain ⟨k7, k8⟩ := P.zeroes_to k1
    obtain ⟨k9, k10⟩ := away k8 k4 k5
    exact .inr (.inl ⟨k7, k9, k10, k6⟩)
  all_goals exact (P.simple _ _ k).elim

omit P in
/-- No access of the stage is sequentially consistent. -/
theorem no_sc {z : Execution} (hs : ∀ k e, z.event k = some e → Simple e) (i : Nat) : ¬ z.IsSc i :=
  fun ⟨_, _, _, _, h, h1⟩ => (hs _ _ h).2.2.1 h1

/-- An update an access names has its place. -/
theorem named (R : ReadsFromReal x) {j w d : Nat} {h : Handle} {e : Event} {a : Option Nat}
    (h3 : x.event j = some (.access h e a d)) (h4 : e.rf = some w) : g (f w) = w := by
    rcases R _ _ _ _ _ _ h3 h4 with ⟨_, _, _, _, k, _⟩ | ⟨k, _⟩ | ⟨_, k, _⟩ |
      ⟨_, _, _, _, k, _⟩ | ⟨_, _, _, _, k, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, k, _⟩ |
      ⟨⟨_, _, _, _, _, _, _, _, _, _, k, _⟩, _⟩
    · exact P.back k rfl
    · exact (P.zeroes_to k).2
    all_goals exact (P.simple _ _ k).elim

/-- A crash leaves one memory. -/
theorem leavesOne (R : ReadsFromReal x) (h : x.LeavesOne) : y.LeavesOne := by
  intro k hk
  obtain ⟨img, h1, h2⟩ := h (g k) (P.crash_of hk)
  refine ⟨img, fun l => ?_, fun j e l r p hj ht hkj hr => ?_⟩
  · rcases h1 l with ⟨u, h3, h4, h5, h6, -⟩ | ⟨h3, -⟩
    · obtain ⟨h7, h8⟩ := P.updates_to h3
      exact .inl ⟨f u, h7, (P.updateValue h4).1, P.hb_iff.mpr (by rwa [h8]), P.mayPersist h8 h6,
        fun _ _ _ _ ⟨_, _, _, h9, _⟩ => (P.simple' _ _ h9).elim⟩
    · exact .inr ⟨h3.trans (P.seedVal l).symm, fun _ _ _ ⟨_, _, _, h9, _⟩ => (P.simple' _ _ h9).elim⟩
  · cases e with
    | access hd e a d =>
      obtain ⟨e₀, d₀, h3, -, rfl⟩ := P.read hj
      obtain ⟨h4, ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩⟩ := ht
      · have h8 : ∀ w, e₀.rf = some w → Hb x w (g k) := fun w hw => by
          have h9 := P.hb_of (hr (f w) (h5.trans (by show e₀.rf.map f = _; rw [hw]; rfl)))
          rwa [P.named R h3 hw] at h9
        obtain ⟨v, h9, h10⟩ := h2 _ _ l e₀.rf p h3 ⟨h4, .inl ⟨rfl, h6, fun hk h => h7 hk (h5.trans (by
          show e₀.rf.map f = _; rw [h]; rfl))⟩⟩ (P.hb_of hkj) h8
        exact ⟨v, by rw [h5]; exact P.readValue h9, h10⟩
      · obtain ⟨-, -, -, -, h8, h9⟩ := P.simple' _ _ hj
        exact absurd (h5.trans h9) (h7 (.inr h8))
    | ctEq => exact (P.simple' _ _ hj).elim
    | crypto => exact (P.simple' _ _ hj).elim
    | _ => exact ht.elim

theorem runtime (R : Runtime x) : Runtime y where
  disjoint := by
    refine ⟨fun a b s gn o l k p h => R.disjoint.1 _ _ _ _ _ _ _ _ (P.created_of h), ?_⟩
    intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 h1 h2 h3 h4 h5
    obtain ⟨h6, h7, h8⟩ := R.disjoint.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (P.created_of h1) (P.created_of h2)
      (fun h => h3 (by rw [← P.fg a, h, P.fg])) h4 h5
    refine ⟨h6, h7, ?_⟩
    rcases h8 with ⟨u, h8, h9⟩ | ⟨u, h8, h9⟩ | h8 | h8
    · obtain ⟨k1, k2⟩ := P.frees_to h8
      exact .inl ⟨f u, k1, P.hb_iff.mpr (by rwa [k2])⟩
    · obtain ⟨k1, k2⟩ := P.frees_to h8
      exact .inr (.inl ⟨f u, k1, P.hb_iff.mpr (by rwa [k2])⟩)
    · exact .inr (.inr (.inl (P.crashBetween.mpr h8)))
    · exact .inr (.inr (.inr (P.crashBetween.mpr h8)))
  freshGen a b c₁ c₂ base s₁ s₂ gn o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ h h1 h2 := by
    obtain ⟨_, h3⟩ := P.alloc_of h1
    obtain ⟨_, h4⟩ := P.alloc_of h2
    exact R.freshGen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun h' => h (by rw [← P.fg a, h', P.fg])) h3 h4
  readsFrom := P.readsFrom R.readsFrom
  coherent j h e a d w h1 h2 := by
    obtain ⟨e₀, d₀, h3, rfl, rfl⟩ := P.read h1
    obtain ⟨w, h4, rfl⟩ := Option.map_eq_some_iff.mp h2
    obtain ⟨h5, h6⟩ := R.coherent _ _ _ _ _ _ h3 h4
    have hw := P.named R.readsFrom h3 h4
    exact ⟨P.survives hw h5, fun u k1 _ => P.overwritten hw (fun u k => h6 u k (meets P.simple h3 u)) u k1⟩
  lockExclusive i j c c' l r r' h1 h2 h3 := by
    rcases R.lockExclusive _ _ c c' l r r' (P.same_of h1 rfl) (P.same_of h2 rfl) (P.apart h3) with
      ⟨t, h, h4, h5⟩ | ⟨t, h, h4, h5⟩ | h | h
    · obtain ⟨k1, k2⟩ := P.same_to h rfl
      exact .inl ⟨f t, k1, P.hb_iff.mpr (by rwa [k2]), P.hb_iff.mpr (by rwa [k2])⟩
    · obtain ⟨k1, k2⟩ := P.same_to h rfl
      exact .inr (.inl ⟨f t, k1, P.hb_iff.mpr (by rwa [k2]), P.hb_iff.mpr (by rwa [k2])⟩)
    · exact .inr (.inr (.inl (P.crashBetween.mpr h)))
    · exact .inr (.inr (.inr (P.crashBetween.mpr h)))
  fresh j h e a d h1 h2 h3 := by
    obtain ⟨e₀, d₀, h4, rfl, rfl⟩ := P.read h1
    have h5 : e₀.rf.map f = none := h3
    have h6 := R.fresh _ _ e₀ _ _ h4 h2 (Option.map_eq_none_iff.mp h5)
    exact fun u k1 _ => P.unwritten (fun u k => h6 u k (meets P.simple h4 u)) u k1
  crashTotal k i h h1 h2 :=
    (R.crashTotal _ _ (P.crash_of h) (P.below.mp h1) fun h' => h2 (by rw [← P.fg i, h', P.fg])).imp P.hb_iff.mpr
      P.hb_iff.mpr
  waitsOrdered i j c c' l h1 h2 h3 :=
    (R.waitsOrdered _ _ c c' l (P.same_of h1 rfl) (P.same_of h2 rfl) (P.apart h3)).imp P.hb_iff.mpr P.hb_iff.mpr
  lockFifo w₁ w₂ a₂ c₁ c₂ l r₂ h1 h2 h3 h4 h5 h6 h7 := by
    obtain ⟨a, r, k1, k2, k3⟩ := R.lockFifo _ _ _ c₁ c₂ l r₂ (P.same_of h1 rfl) (P.same_of h2 rfl) h3 (P.hb_of h4)
      (P.same_of h5 rfl) (P.hb_of h6) fun h => h7 (P.crashBetween.mpr h)
    obtain ⟨k4, k5⟩ := P.same_to k1 rfl
    exact ⟨f a, r, k4, P.hb_iff.mpr (by rwa [k5]), P.hb_iff.mpr (by rwa [k5])⟩
  scOrder := ⟨fun _ _ => False, fun _ h => h, fun _ _ _ h _ => h, fun i _ h => (no_sc P.simple' i h).elim,
    fun i _ h => (no_sc P.simple' i h).elim, fun j h e a d w v h1 h2 => ((P.simple' _ _ h1).2.2.1 h2).elim,
    fun j h e a d v h1 h2 => ((P.simple' _ _ h1).2.2.1 h2).elim⟩
  rmwAtomic i j h₁ e₁ a₁ d₁ h₂ e₂ a₂ d₂ h _ h1 := ((P.simple' _ _ h).2.2.2.1 h1).elim
  joinEnded j c c' h := by
    obtain ⟨e, shp, h1 | ⟨_, _, _, h1⟩, h2, h3⟩ := R.joinEnded _ c c' (P.same_of h rfl)
    · obtain ⟨k1, k2⟩ := P.same_to h1 rfl
      have calm : ∀ k, f e < k → k < j → ¬ (y.event k = some .crash ∨ y.event k = some .crashWarm) := fun k k3 k4 h =>
        (P.crash_of h).elim (h3 (g k) ((P.lt_left k2).mp k3) ((P.mono _ _).mpr k4)).1
          (h3 (g k) ((P.lt_left k2).mp k3) ((P.mono _ _).mpr k4)).2
      exact ⟨f e, shp, .inl k1, (P.lt_left k2).mpr h2, fun k k3 k4 =>
        ⟨fun h => calm k k3 k4 (.inl h), fun h => calm k k3 k4 (.inr h)⟩⟩
    · exact (P.simple _ _ h1).elim
  waitBeforeAcquire a c l r h := by
    obtain ⟨w, h1, h2, h3, h4⟩ := R.waitBeforeAcquire _ c l r (P.same_of h rfl)
    obtain ⟨k1, k2⟩ := P.same_to h1 rfl
    exact ⟨f w, k1, P.hb_iff.mpr (by rwa [k2]), fun h => h3 (by have := P.crashBetween.mp h; rwa [k2] at this),
      fun k r' k3 k4 k5 => h4 _ r' (P.same_of k3 rfl) (by have := P.hb_of k4; rwa [k2] at this) (P.hb_of k5)⟩
  waitOnce w₁ w₂ c l h1 h2 h3 := by
    rcases R.waitOnce _ _ c l (P.same_of h1 rfl) (P.same_of h2 rfl) (P.hb_of h3) with h | ⟨a, r, k1, k2, k3⟩
    · exact .inl (P.crashBetween.mpr h)
    · obtain ⟨k4, k5⟩ := P.same_to k1 rfl
      exact .inr ⟨f a, r, k4, P.hb_iff.mpr (by rwa [k5]), P.hb_iff.mpr (by rwa [k5])⟩
  partsInLine := partsInLine_whole fun _ _ _ _ _ h => (P.simple' _ _ h).2.2.2.2
  leavesOne := P.leavesOne R.readsFrom R.leavesOne

theorem outsideWrite {outside : Ctx → Bool} {i : Nat} (h : y.IsScOrOutside outside i) :
    x.IsScOrOutside outside (g i) := by
  rcases h with h | ⟨h, e, a, d, h1, h2, h3⟩
  · exact (no_sc P.simple' i h).elim
  · obtain ⟨e₀, d₀, h4, rfl, rfl⟩ := P.read h1
    exact .inr ⟨h, e₀, none, d₀, h4, h2, h3⟩

theorem mca {outside : Ctx → Bool} (h : x.MultiCopyAtomic outside) : y.MultiCopyAtomic outside := by
  obtain ⟨S, h1, h2, h3, h4, -, -⟩ := h
  refine ⟨fun i j => S (g i) (g j), fun i => h1 _, fun i j k => h2 _ _ _, fun i j hi hj hn => ?_,
    fun i j hi hj hb => ?_, fun j h e a d w v h1 h2 => ((P.simple' _ _ h1).2.2.1 h2).elim,
    fun j h e a d v h1 h2 => ((P.simple' _ _ h1).2.2.1 h2).elim⟩
  · exact h3 _ _ (P.outsideWrite hi) (P.outsideWrite hj) fun h => hn (by rw [← P.fg i, h, P.fg])
  · exact h4 _ _ (P.outsideWrite hi) (P.outsideWrite hj) (P.hb_of hb)

end Ported

end Gabbro.Core.Lang.M0a.Port
