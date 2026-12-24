module

public import Core.Trusted.Proofs.Ideal.MoveB.Folds
public import Core.Trusted.Proofs.Memory.Order.Forward
import Mathlib.Logic.Relation

/-
  Happens-before when a quiet event exchanges its place with its neighbour: every pair is ordered as before, but that
      the
  neighbour no longer happens before the quiet event (`Exchanged.hb`, `Exchanged.hb_quiet`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x y : Execution} {f : Nat → Nat} {m o : Nat} {c : Ctx}

namespace Swapped

theorem between (S : Swapped x y f m o c) {a b k : Nat} (ha : a ≠ m) (hb : b ≠ m) (hk : f k ≠ m) (h1 : f a < k)
    (h2 : k < f b) : a < f k ∧ f k < b := by
  rw [← S.inv k] at h1 h2
  exact ⟨(S.lt_iff ha hk).mp h1, (S.lt_iff hk hb).mp h2⟩

/-- The event at `k` of `y`, which names no position, stands in `x`, and is not the quiet one. -/
theorem back (S : Swapped x y f m o c) {k : Nat} {e : Ev} (h : y.event k = some e) (he : e.refers = false)
    (hs : e.still = false) : x.event (f k) = some e ∧ f k ≠ m :=
  ⟨S.same_back he h, S.ne (S.same_back he h) hs⟩

theorem calm (S : Swapped x y f m o c) {a b : Nat} (ha : a ≠ m) (hb : b ≠ m)
    (h : ∀ k, a < k → k < b → x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm) :
    ∀ k, f a < k → k < f b → y.event k ≠ some .crash ∧ y.event k ≠ some .crashWarm := by
  intro k h1 h2
  constructor
  · intro h3
    obtain ⟨h4, h5⟩ := S.back h3 rfl rfl
    obtain ⟨h6, h7⟩ := S.between ha hb h5 h1 h2
    exact (h _ h6 h7).1 h4
  · intro h3
    obtain ⟨h4, h5⟩ := S.back h3 rfl rfl
    obtain ⟨h6, h7⟩ := S.between ha hb h5 h1 h2
    exact (h _ h6 h7).2 h4

theorem newest (S : Swapped x y f m o c) {l w u : Nat} {h : Handle} {e : Event} (hu : u ≠ m)
    (H : newestDevWriteAt x.event l w u h e) : newestDevWriteAt y.event l (f w) (f u) h e := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H
  have hw : w ≠ m := S.ne h1 rfl
  refine ⟨S.same rfl h1, h2, h3, (S.lt_iff hw hu).mpr h4, fun w' h' e' a1 a2 a3 a4 => ?_, fun k a1 a2 a3 => ?_,
    fun k a1 a2 a3 => ?_, fun k a1 a2 d a3 => ?_, ?_⟩
  · obtain ⟨b1, b2⟩ := S.back a3 rfl rfl
    obtain ⟨b3, b4⟩ := S.between hw hu b2 a1 a2
    refine (h5 _ _ _ b3 b4 b1 a4).imp_right fun ⟨k, d1, d2, d3⟩ => ?_
    have hk : k ≠ m := by
      rcases d3 with d3 | d3 | ⟨d, d3⟩ | ⟨v, d3, -⟩ <;> exact S.ne d3 rfl
    have d4 := (S.lt_iff b2 hk).mpr d1
    rw [S.inv] at d4
    refine ⟨f k, d4, (S.lt_iff hk hu).mpr d2, d3.imp (S.same rfl) (Or.imp (S.same rfl) (Or.imp
      (fun ⟨d, d5⟩ => ⟨d, S.same rfl d5⟩) fun ⟨v, d5, d6⟩ => ⟨v, S.same rfl d5, ?_⟩))⟩
    have d7 := (S.queued l h' e' b2 hk).2
    rw [S.inv] at d7
    exact d7.trans d6
  · obtain ⟨b1, b2⟩ := S.back a3 rfl rfl
    obtain ⟨b3, b4⟩ := S.between hw hu b2 a1 a2
    exact h6 _ b3 b4 b1
  · obtain ⟨b1, b2⟩ := S.back a3 rfl rfl
    obtain ⟨b3, b4⟩ := S.between hw hu b2 a1 a2
    exact h7 _ b3 b4 b1
  · obtain ⟨b1, b2⟩ := S.back a3 rfl rfl
    obtain ⟨b3, b4⟩ := S.between hw hu b2 a1 a2
    exact h8 _ b3 b4 _ b1
  · exact (S.queued l h e hw hu).1.trans h9

theorem pending (S : Swapped x y f m o c) {l w u : Nat} {h : Handle} {e : Event} (hu : u ≠ m)
    (H : pendingDevWriteAt x.event l w u h e) : pendingDevWriteAt y.event l (f w) (f u) h e := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  have hw : w ≠ m := S.ne h1 rfl
  refine ⟨S.same rfl h1, h2, h3, (S.lt_iff hw hu).mpr h4, fun k a1 a2 => ⟨fun a3 => ?_, fun a3 => ?_, fun d a3 => ?_⟩,
    (S.queued l h e hw hu).1.trans h6⟩
  · obtain ⟨b1, b2⟩ := S.back a3 rfl rfl
    obtain ⟨b3, b4⟩ := S.between hw hu b2 a1 a2
    exact (h5 _ b3 b4).1 b1
  · obtain ⟨b1, b2⟩ := S.back a3 rfl rfl
    obtain ⟨b3, b4⟩ := S.between hw hu b2 a1 a2
    exact (h5 _ b3 b4).2.1 b1
  · obtain ⟨b1, b2⟩ := S.back a3 rfl rfl
    obtain ⟨b3, b4⟩ := S.between hw hu b2 a1 a2
    exact (h5 _ b3 b4).2.2 _ b1

/-- A hand-over between two events that keep their order is one at their new places. -/
theorem hand (S : Swapped x y f m o c) {a b : Nat} (h : ¬ (a = m ∧ b = o)) (h' : ¬ (a = o ∧ b = m))
    (H : canonicalHandoff x.event a b) : canonicalHandoff y.event (f a) (f b) := by
  obtain ⟨h0, H⟩ := H
  refine ⟨(S.lt a b h h').mpr h0, ?_⟩
  rcases H with ⟨c1, c2, l, r, h1, h2, h3⟩ | ⟨c1, d, hd, au, shp, e, h1, h2, h3, hf⟩ | ⟨⟨e, h1⟩, h2⟩ |
    ⟨c1, d, hd, shp, e, h1, h2, h3, hf⟩ |
    ⟨c1, hd, d, sz, a1, shp, c2, b1, s1, g1, o1, l1, k1, p1, d1, y1, h1, h2, ⟨c3, o3, l3, k3, p3, d3, s3, y3, h3, h4⟩,
      ⟨sh2, h5, h6⟩⟩ | ⟨c1, q, msg, h1, h2, h3⟩ | ⟨h1, e, h2⟩ | ⟨c1, c2, l, h1, h2⟩
  · have ha : a ≠ m := S.ne h1 rfl
    have hb : b ≠ m := S.ne h2 rfl
    refine Or.inl ⟨c1, c2, l, r, S.same rfl h1, S.same rfl h2, fun k a1 a2 c'' r' => ⟨fun a3 => ?_, fun a3 => ?_⟩⟩
    · obtain ⟨b1, b2⟩ := S.back a3 rfl rfl
      obtain ⟨b3, b4⟩ := S.between ha hb b2 a1 a2
      exact (h3 _ b3 b4 c'' r').1 b1
    · obtain ⟨b1, b2⟩ := S.back a3 rfl rfl
      obtain ⟨b3, b4⟩ := S.between ha hb b2 a1 a2
      exact (h3 _ b3 b4 c'' r').2 b1
  · exact Or.inr (Or.inl ⟨c1, d, hd, _, shp, _, S.some_ h1, S.some_ h2, (Ev.recite_ctx _ e).trans h3,
      (Ev.recite_ofHw _ e).trans hf⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨_, S.some_ h1⟩, h2.imp (S.same rfl) (S.same rfl)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, d, hd, shp, _, S.same rfl h1, S.some_ h2, (Ev.recite_ctx _ e).trans h3,
      (Ev.recite_ofHw _ e).trans hf⟩)))
  · have ha : a ≠ m := S.ne h1 rfl
    have ha1 : a1 ≠ m := by rcases h3 with h3 | ⟨n, h3⟩ <;> exact S.ne h3 rfl
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, hd, d, sz, f a1, shp, c2, b1, s1, g1, o1, l1, k1, p1, d1, y1,
      S.same rfl h1, (S.lt_iff ha1 ha).mpr h2, ⟨c3, o3, l3, k3, p3, d3, s3, y3,
        h3.imp (S.same rfl) fun ⟨n, h7⟩ => ⟨n, S.same rfl h7⟩, fun a' c4 s4 o4 l4 k4 p4 d4 q4 y4 a2 a3 => ⟨fun a4 => ?_,
          fun n a4 => ?_⟩⟩, ⟨sh2, h5.imp (S.same rfl) fun ⟨n, h7⟩ => ⟨n, S.same rfl h7⟩, h6⟩⟩))))
    · obtain ⟨b1, b2⟩ := S.back a4 rfl rfl
      obtain ⟨b3, b4⟩ := S.between ha1 ha b2 a2 a3
      exact (h4 _ _ _ _ _ _ _ _ _ _ b3 b4).1 b1
    · obtain ⟨b1, b2⟩ := S.back a4 rfl rfl
      obtain ⟨b3, b4⟩ := S.between ha1 ha b2 a2 a3
      exact (h4 _ _ _ _ _ _ _ _ _ _ b3 b4).2 n b1
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, q, msg, S.same rfl h1, S.same rfl h2, h3⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.imp (S.same rfl) (S.same rfl), _, S.some_ h2⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c1, c2, l, S.same rfl h1, S.same rfl h2⟩))))))

theorem cite_lt (f : Nat → Nat) {k j : Nat} (h : j < k) : cite f k j = f j :=
  if_neg (Nat.ne_of_lt (Nat.lt_succ_of_lt h))

/-- The order through a device goes from no quiet event to no quiet event. -/
theorem _root_.Gabbro.Core.Axiomatic.Execution.ThroughDevice.loud {i j : Nat} (h : x.ThroughDevice i j) :
    (∃ e, x.event i = some e ∧ e.still = false) ∧ ∃ e, x.event j = some e ∧ e.still = false := by
  obtain ⟨w, r, h1, e1, a1, d1, h2, e2, a2, d2, hw, hr, -, -, -, -, -, -, ha, hb⟩ := h
  constructor
  · rcases ha with ⟨rfl, ha⟩ | ⟨-, ha⟩
    · exact ⟨_, hw, by simp only [Ev.still, ha, Order.atomic, Bool.not_true, Bool.false_and]⟩
    · exact ⟨_, ha, rfl⟩
  · rcases hb with ⟨rfl, hb⟩ | ⟨-, hb⟩
    · exact ⟨_, hr, by simp only [Ev.still, hb, Order.atomic, Bool.not_true, Bool.false_and]⟩
    · exact ⟨_, hb, rfl⟩

theorem through (S : Swapped x y f m o c) {a b : Nat} (H : x.ThroughDevice a b) : y.ThroughDevice (f a) (f b) := by
  obtain ⟨w, r, h1, e1, a1, d1, h2, e2, a2, d2, hw, hr, k1, k2, k3, k4, hwr, hd, ha, hb⟩ := H
  refine ⟨f w, f r, h1, _, _, d1, h2, _, _, d2, S.some_ hw, S.some_ hr, k1, ?_, k3, k4, ?_, S.deviceAt hw hd,
    ha.imp (fun h => ⟨congrArg f h.1, h.2⟩) fun h => ⟨(S.po _ _).mpr h.1, S.same rfl h.2⟩,
    hb.imp (fun h => ⟨congrArg f h.1, h.2⟩) fun h => ⟨(S.po _ _).mpr h.1, S.same rfl h.2⟩⟩
  · show e2.rf.map (cite f r) = some (f w)
    rw [k2]
    exact congrArg some (cite_lt f hwr)
  · rcases S.cites r _ w hr (Or.inl (Or.inl k2)) with ⟨-, h⟩ | h
    · exact h
    · omega

/-- Synchronisation between two events that keep their order. -/
theorem sw (S : Swapped x y f m o c) {a b : Nat} (h : ¬ (a = m ∧ b = o)) (h' : ¬ (a = o ∧ b = m)) (H : Sw x a b) :
    Sw y (f a) (f b) := by
  have lt := S.lt a b h h'
  have noSpawn : ∀ {d : Ctx}, b ≠ m → (¬ ∃ s c₀ d', s < b ∧ x.event s = some (.spawn c₀ d d')) →
      ¬ ∃ s c₀ d', s < f b ∧ y.event s = some (.spawn c₀ d d') := by
    rintro d hb h1 ⟨s, c₀, d', h2, h3⟩
    obtain ⟨h4, h5⟩ := S.back h3 rfl rfl
    rw [← S.inv s] at h2
    exact h1 ⟨f s, c₀, d', (S.lt_iff h5 hb).mp h2, h4⟩
  rcases H with ⟨h1, e1, a1, d1, h2, e2, a2, d2, k1, k2, k3, k4, k5, k6, k7, k8⟩ | H | ⟨c1, c2, d, e, k1, k2, k3, k4,
      k5⟩ |
    ⟨c1, c2, shp, k1, k2, k3⟩ | ⟨k1, ⟨c1, c2, hs, e, shp, k2, k3, k4⟩ | ⟨c1, c2, hs, c3, shp, k2, k3⟩⟩ |
    ⟨hd, e, a1, d, c1, h2, shp, k1, k2, k3, k4, k5, k6, k7, k8⟩ | ⟨hd, e, c1, h2, shp, k1, k2, k3, k4, k5, k6, k7, k8⟩ |
    ⟨hd, c1, dd, a1, shp, c2, h2, s2, k1, k2, k3, k4, k5, k6, k7, k8⟩ |
    ⟨hd, c1, dd, shp, c2, h2, s2, k1, k2, k3, k4, k5, k6, k7, k8⟩ | ⟨hd, e, l, k1, k2⟩ | ⟨hd, e, v, k1, k2, k3⟩ |
    ⟨c1, c2, hs, hd, shp, s2, k1, k2, k3, k4⟩ | H
  · refine Or.inl ⟨h1, _, _, d1, h2, _, _, d2, S.some_ k1, S.some_ k2, k3, k4, k5, ?_, k7, lt.mpr k8.1, k8.2.1,
      fun hd => k8.2.2 ?_⟩
    · show e2.rf.map (cite f b) = some (f a)
      rw [k6]
      exact congrArg some (cite_lt f k8.1)
    · have h3 := S.symm.deviceAt (S.some_ k1) hd
      rw [S.inv] at h3
      exact h3
  · refine Or.inr (Or.inl ?_)
    rw [S.handx] at H
    rw [S.handy]
    exact S.hand h h' H
  · exact Or.inr (Or.inr (Or.inl ⟨c1, c2, d, _, lt.mpr k1, S.same rfl k2, S.some_ k3, (Ev.recite_ctx _ _).trans k4,
      (Ev.recite_ofHw _ _).trans k5⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, c2, shp, S.same rfl k1, S.same rfl k2, lt.mpr k3⟩)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨lt.mpr k1, Or.inl ⟨c1, c2, hs, _, shp, S.same rfl k2, S.some_ k3,
      ?_⟩⟩))))
    rcases k4 with ⟨k4, k5⟩ | ⟨c3, h3, a3, s3, rfl⟩ | ⟨c3, h3, s3, rfl⟩
    · exact Or.inl ⟨(Ev.recite_ctx _ _).trans k4, (Ev.recite_ofHw _ _).trans k5⟩
    · exact Or.inr (Or.inl ⟨c3, h3, _, s3, rfl⟩)
    · exact Or.inr (Or.inr ⟨c3, h3, s3, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨lt.mpr k1, Or.inr ⟨c1, c2, hs, c3, shp, S.same rfl k2,
      S.same rfl k3⟩⟩))))
  · have hb : b ≠ m := S.ne k2 rfl
    by_cases ha : a = m
    · subst ha
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd, _, _, d, c1, h2, shp, S.some_ k1, S.same rfl k2, k3,
          k4,
        lt.mpr k5, fun k h1 h2 => ?_, k7, noSpawn hb k8⟩)))))
      have key : ∀ e, y.event k = some e → e.refers = false → e.still = false → x.event o ≠ some e →
          a < f k ∧ f k < b := fun e h3 h4 h5 h0 => by
        obtain ⟨h6, h7⟩ := S.back h3 h4 h5
        have h8 : f k ≠ o := by
          intro h8
          rw [h8] at h6
          exact h0 h6
        rw [← S.inv k] at h1 h2
        exact ⟨(S.lt a (f k) (fun h => h8 h.2) fun h => h7 h.2).mp h1, (S.lt_iff h7 hb).mp h2⟩
      constructor
      · intro h3
        obtain ⟨h4, h5⟩ := key _ h3 rfl rfl S.noCrash.1
        exact (k6 _ h4 h5).1 (S.back h3 rfl rfl).1
      · intro h3
        obtain ⟨h4, h5⟩ := key _ h3 rfl rfl S.noCrash.2
        exact (k6 _ h4 h5).2 (S.back h3 rfl rfl).1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd, _, _, d, c1, h2, shp, S.some_ k1, S.same rfl k2, k3, k4,
        lt.mpr k5, S.calm ha hb k6, k7, noSpawn hb k8⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd, e, c1, h2, shp, S.same rfl k1, S.same rfl k2,
      k3, k4,
      lt.mpr k5, S.calm (S.ne k1 rfl) (S.ne k2 rfl) k6, k7, noSpawn (S.ne k2 rfl) k8⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd, c1, dd, _, shp, c2, h2, s2, S.some_ k1,
      S.same rfl k2, k3, k4, lt.mpr k5, S.calm (S.ne k1 rfl) (S.ne k2 rfl) k6, k7, noSpawn (S.ne k2 rfl) k8⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd, c1, dd, shp, c2, h2, s2,
      S.same rfl k1, S.same rfl k2, k3, k4, lt.mpr k5, S.calm (S.ne k1 rfl) (S.ne k2 rfl) k6, k7,
      noSpawn (S.ne k2 rfl) k8⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd, e, l,
      S.newest (S.ne k2 rfl) k1, S.same rfl k2⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd, e, v, S.same rfl
      k1,
      S.same rfl k2, S.pending (S.ne k2 rfl) k3⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, c2, hs,
      hd, shp,
      s2, S.same rfl k1, S.same rfl k2, lt.mpr k3, S.calm (S.ne k1 rfl) (S.ne k2 rfl) k4⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (S.through H))))))))))))

end Swapped

/-- Synchronisation goes forward. -/
theorem Sw.lt {a b : Nat} (H : Sw x a b) (hpo : ∀ a b, x.po a b → a < b) (hh : x.handoff = canonicalHandoff x.event) :
    a < b := (H.forth hpo hh).1

/-- An edge of happens-before. -/
def Edge (x : Execution) (a b : Nat) : Prop := x.po a b ∨ Sw x a b

theorem Edge.hb {a b : Nat} (h : Edge x a b) : Hb x a b := h.elim (fun h => .po h) fun h => .sw h

theorem plain_order {o : Order} (h : (!o.atomic) = true) : o.releases = false ∧ o.acquires = false := by
  cases o <;> first | exact ⟨rfl, rfl⟩ | cases h

theorem hb_edges {a b : Nat} : Hb x a b ↔ Relation.TransGen (Edge x) a b := by
  constructor
  · intro h
    induction h with
    | po h => exact .single (Or.inl h)
    | sw h => exact .single (Or.inr h)
    | trans _ _ h1 h2 => exact h1.trans h2
  · intro h
    induction h with
    | single h => exact Edge.hb h
    | tail _ h ih => exact ih.trans (Edge.hb h)

end Gabbro.Core.Axiomatic
