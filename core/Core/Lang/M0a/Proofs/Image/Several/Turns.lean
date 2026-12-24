module

public import Core.Lang.M0a.Proofs.Image.Several.Deeds

/-
  What the books keep, over the three deeds of a queue: a thread enters it, the first takes the lock, the holder leaves.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {tr : STrace} {img : SImage} {W : Sites} {B B' : Book} {g : Ring} {b e i j k l m n p t w : Nat}

theorem in_first : InWord m (8 * m) :=
  ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos 7)⟩

/-- Who stands behind a node after a thread entered: whoever did before, or the new one behind the last node. -/
theorem behind_enter {f : Nat} {r : List (Nat × Nat)} {h h' : Bool} {o o' : Option Nat} {s s' : Bool}
    (hb : Ring.Behind ⟨s, f, r ++ [(k, m)], h, o⟩ j p) :
    Ring.Behind ⟨s', f, r, h', o'⟩ j p ∨ j = k ∧ (f :: r.map Prod.snd).getLast? = some p := by
  obtain ⟨l₁, m', l₂, h1, h2⟩ := hb
  change r ++ [(k, m)] = l₁ ++ (j, m') :: l₂ at h1
  rcases List.eq_nil_or_concat l₂ with rfl | ⟨l₃, y, rfl⟩
  · obtain ⟨rfl, h3⟩ := List.append_inj' h1 rfl
    cases h3
    exact .inr ⟨rfl, h2⟩
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at h1
    obtain ⟨rfl, _⟩ := List.append_inj' h1 rfl
    exact .inl ⟨l₁, m', l₃, rfl, h2⟩

/-- A thread gives its node to the queue and stands in it. -/
theorem Ordered.enter {pend : Nat → List Nat} (h : Ordered tr img W (n + 1) { B with pend := pend } fun _ => none)
    (hs : Settled tr img n k B) (hk : B.live k) (h1 : LocksAt tr img n k (W.tail l)) (h2 : (B.ring l).shared = true)
    (h3 : W.node l m) (h4 : ∀ b, InWord m b → B.own b = some k) (h5 : ∀ e ∈ (B.ring l).line, e.1 ≠ k)
    (h6 : pend k = []) :
    Ordered tr img W (n + 1)
      (B.turn l { B.ring l with line := (B.ring l).line ++ [(k, m)] } (handed B.own (InWord m) none) pend)
      fun _ => none := by
  have hold : ∀ b j, handed B.own (InWord m) none b = some j → ¬ InWord m b ∧ B.own b = some j := by
    intro b j hb
    by_cases h8 : InWord m b
    · cases (handed_in h8).symm.trans hb
    · exact ⟨h8, (handed_out h8).symm.trans hb⟩
  have hnone : ∀ b, B.own b = none → handed B.own (InWord m) none b = none := by
    intro b hb
    by_cases h8 : InWord m b
    · exact handed_in h8
    · exact (handed_out h8).trans hb
  have q := h.ring l h2
  refine ⟨fun b j hb => h.own b j (hold b j hb).2, fun b j hb => h.owner b j (hold b j hb).2,
    fun b j e hb => h.ended b j e (hold b j hb).2, fun j s hj => ?_, h.atom, turned ?_ fun l' hll hl => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h.pend j s hj
    refine ⟨a1, a2, a3, fun b hh => (handed_out fun h8 => ?_).trans (a4 b hh)⟩
    cases (h4 b h8).symm.trans (a4 b hh)
    exact none_in h6 hj
  · have hn : Ring.nodes { B.ring l with line := (B.ring l).line ++ [(k, m)] } = (B.ring l).nodes ++ [m] := by
      show _ :: List.map _ (_ ++ _) = _ :: _ ++ _
      rw [List.map_append]
      rfl
    have hfirst : (B.ring l).held = true → ∀ {j p},
        Ring.First { B.ring l with line := (B.ring l).line ++ [(k, m)] } j p → (B.ring l).First j p := by
      rintro h8 j p ⟨r, h9⟩
      change (B.ring l).line ++ [(k, m)] = _ at h9
      cases h10 : (B.ring l).line with
      | nil => exact absurd h10 (q.used h8)
      | cons a r' =>
        rw [h10] at h9
        cases h9
        exact ⟨r', h10⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rw [hn] at hw
      rcases List.mem_append.mp hw with hw | hw
      · exact ⟨(q.node w hw).1, fun b hb => hnone b ((q.node w hw).2 b hb)⟩
      · cases List.mem_singleton.mp hw
        exact ⟨h3, fun b hb => handed_in hb⟩
    · rw [hn]
      refine List.nodup_append.mpr ⟨q.once, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
      intro a ha c hc hac
      cases List.mem_singleton.mp hc
      subst hac
      cases ((q.node a ha).2 _ in_first).symm.trans (h4 _ in_first)
    · show (List.map _ (_ ++ _)).Nodup
      rw [List.map_append]
      refine List.nodup_append.mpr ⟨q.one, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
      intro a ha c hc hac
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      cases List.mem_singleton.mp hc
      exact h5 e he hac
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact q.live e he
      · cases List.mem_singleton.mp he
        exact hk
    · exact fun _ h8 => List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp h8).2
    · exact fun b hb hf => ⟨hnone b (q.free b hb hf).1, (q.free b hb hf).2⟩
    · exact fun b hb => ⟨hnone b (q.tail b hb).1, (q.tail b hb).2⟩
    · intro e he b hb i hi hh
      rcases List.mem_append.mp he with he | he
      · exact q.mine e he b hb i hi hh
      · cases List.mem_singleton.mp he
        exact (h.own b k (h4 b hb) hk i hi hh.hits).imp id And.left
    · intro j p hp b hb i hi hh
      rcases behind_enter hp with hq | ⟨rfl, hq⟩
      · rcases q.before j p hq b hb i hi hh with h8 | h8 | h8 | ⟨h8, _⟩
        · exact .inl h8
        · exact .inr (.inl h8)
        · exact .inr (.inr (.inl h8))
        · cases h8
      · rcases q.last p hq b hb i hi hh with ⟨e, he, ⟨j', h8⟩, h9⟩ | h8 | h8 | ⟨h8, _⟩
        · refine .inr (.inl (.of_step ?_ (locks_thread h1)))
          rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
          · exact .inr (h9.elim (fun h9 => h9 ▸ locks_lt h8 h1 he) fun h9 => h9.trans (locks_lt h8 h1 he))
          · exact h9
        · exact .inr (.inl (h8.knows hk hi))
        · exact .inr (.inr (.inl h8))
        · cases h8
    · intro p hp b hb i hi hh
      rw [hn, List.getLast?_append, List.getLast?_singleton, Option.some_or] at hp
      cases hp
      exact .inl ⟨n, Nat.lt_succ_self n, ⟨k, h1⟩, hs b (h4 b hb) i hi hh⟩
    · intro r hr
      obtain ⟨a1, a2, a3⟩ := q.left r hr
      exact ⟨a1, a2, fun h8 j p h9 => a3 h8 j p (hfirst h8 h9)⟩
  · exact (h.ring l' hl).turn (fun b _ hb => hnone b hb) (h.ring l' hl).live
      fun i hi => hi

/-- The first in the queue takes the lock and what it keeps. -/
theorem Ordered.take {pend : Nat → List Nat} (h : Ordered tr img W (n + 1) { B with pend := pend } fun _ => none)
    (h1 : (B.ring l).shared = true) (h2 : (B.ring l).First k m) (h3 : (B.ring l).held = false)
    (h4 : ∀ e, (B.ring l).left = some e → ∃ j, e < j ∧ j < n ∧ LocksAt tr img j k (B.ring l).front) :
    Ordered tr img W (n + 1) (B.turn l { B.ring l with held := true } (handed B.own (W.keeps l) (some k)) pend)
      fun _ => none := by
  have q := h.ring l h1
  have hk : B.live k := q.live _ h2.mem
  have hold : ∀ b j, handed B.own (W.keeps l) (some k) b = some j → W.keeps l b ∧ j = k ∨ B.own b = some j := by
    intro b j hb
    by_cases h8 : W.keeps l b
    · cases (handed_in h8).symm.trans hb
      exact .inl ⟨h8, rfl⟩
    · exact .inr ((handed_out h8).symm.trans hb)
  have hleft : ∀ r, (B.ring l).left = some r → Knows tr img (n + 1) k r := by
    intro r hr
    obtain ⟨j, a1, a2, a3⟩ := h4 r hr
    obtain ⟨_, ⟨j', a4⟩, _⟩ := q.left r hr
    exact .of_before (locks_lt a4 a3 a1) (locks_thread a3) (Nat.lt_succ_of_lt a2)
  refine ⟨?_, ?_, ?_, ?_, h.atom, turned ?_ fun l' hll hl => ?_⟩
  · intro b j hb hj i hi hh
    rcases hold b j hb with ⟨h8, rfl⟩ | h8
    · refine .inr ⟨?_, fun s hs h9 => ?_⟩
      · rcases (q.free b h8 h3).2 i hi hh with h9 | ⟨r, h9, h10⟩
        · exact h9.knows hk hi
        · exact h10.elim (fun h => h ▸ hleft r h9) fun h10 j' a1 a2 => h10.trans (hleft r h9 j' a1 a2)
      · cases ((h.pend j s hs).2.2.2 b h9).symm.trans (q.free b h8 h3).1
    · exact h.own b j h8 hj i hi hh
  · intro b j hb
    rcases hold b j hb with ⟨_, rfl⟩ | h8
    · exact .inl hk
    · exact h.owner b j h8
  · intro b j e hb hj
    rcases hold b j hb with ⟨_, rfl⟩ | h8
    · exact absurd hk hj
    · exact h.ended b j e h8 hj
  · intro j s hj
    obtain ⟨a1, a2, a3, a4⟩ := h.pend j s hj
    refine ⟨a1, a2, a3, fun b hh => (handed_out fun h8 => ?_).trans (a4 b hh)⟩
    cases (a4 b hh).symm.trans (q.free b h8 h3).1
  · refine ⟨fun w hw => ⟨(q.node w hw).1, fun b hb => (handed_out fun h8 => ?_).trans ((q.node w hw).2 b hb)⟩, q.once,
      q.one, q.live, fun _ h8 => ?_, fun _ _ h8 => ?_,
      fun b hb => ⟨(handed_out fun h8 => W.keeps_tail l l b h8 hb).trans (q.tail b hb).1, (q.tail b hb).2⟩, q.mine,
      q.before, q.last, fun r hr => ?_⟩
    · exact W.keeps_node l l w b h8 (q.node w hw).1 hb
    · have h9 := h2.mem
      rw [show (B.ring l).line = [] from h8] at h9
      cases h9
    · cases h8
    · obtain ⟨a1, a2, _⟩ := q.left r hr
      refine ⟨a1, a2, fun _ j p h8 => ?_⟩
      cases (first_one h2 h8).1
      exact hleft r hr
  · have q' := h.ring l' hl
    refine q'.turn (fun b hb h8 => (handed_out fun h9 => ?_).trans h8) q'.live fun i hi => hi
    rcases hb with ⟨w, hw, hb⟩ | hb | hb
    · exact W.keeps_node l l' w b h9 (q'.node w hw).1 hb
    · exact W.keeps_tail l l' b h9 hb
    · exact hll (W.keeps_one l' l b hb h9)

/-- Who stands behind a node after the first left, did before. -/
theorem behind_leave {f : Nat} {r : List (Nat × Nat)} {h h' : Bool} {o o' : Option Nat} {s s' : Bool}
    (hb : Ring.Behind ⟨s, m, r, h, o⟩ j p) : Ring.Behind ⟨s', f, (k, m) :: r, h', o'⟩ j p := by
  obtain ⟨l₁, m', l₂, h1, h2⟩ := hb
  change r = _ at h1
  refine ⟨(k, m) :: l₁, m', l₂, congrArg _ h1, ?_⟩
  change (m :: l₁.map Prod.snd).getLast? = _ at h2
  show (f :: m :: l₁.map Prod.snd).getLast? = _
  rw [List.getLast?_cons_cons]
  exact h2

/-- The holder leaves: its node is the new front, and the front was before is its own. -/
theorem Ordered.leave {pend : Nat → List Nat}
    (h : Ordered tr img W (n + 1) { B with pend := pend } fun l' => if l' = l then some n else none)
    (hs : Settled tr img n k B) (h1 : LocksAt tr img n k m) (h2 : (B.ring l).shared = true)
    (h3 : (B.ring l).First k m) (h4 : (B.ring l).held = true)
    (h7 : ∀ b, W.keeps l b → B.own b = some k) (h6 : pend k = []) :
    Ordered tr img W (n + 1) (B.turn l ⟨true, m, (B.ring l).line.tail, false, some n⟩
      (handed (handed B.own (W.keeps l) none) (InWord (B.ring l).front) (some k)) pend) fun _ => none := by
  have q := h.ring l h2
  have hk : B.live k := q.live _ h3.mem
  have hfront := q.node (B.ring l).front List.mem_cons_self
  obtain ⟨rest, h5⟩ := h3
  have h3 : (B.ring l).First k m := ⟨rest, h5⟩
  have hx : (if l = l then some n else none) = some n := if_pos rfl
  have honce : ((B.ring l).front :: m :: rest.map Prod.snd).Nodup := by
    have h7 := q.once
    rwa [Ring.nodes, h5] at h7
  have hne : ∀ w ∈ m :: rest.map Prod.snd, w ≠ (B.ring l).front :=
    fun w hw h8 => (List.nodup_cons.mp honce).1 (h8 ▸ hw)
  have hsub : ∀ w ∈ m :: rest.map Prod.snd, w ∈ (B.ring l).nodes := by
    intro w hw
    rw [Ring.nodes, h5]
    exact List.mem_cons_of_mem _ hw
  have hown : ∀ b j, handed (handed B.own (W.keeps l) none) (InWord (B.ring l).front) (some k) b = some j →
      InWord (B.ring l).front b ∧ j = k ∨ B.own b = some j := by
    intro b j hb
    by_cases h8 : InWord (B.ring l).front b
    · cases (handed_in h8).symm.trans hb
      exact .inl ⟨h8, rfl⟩
    · have h9 := (handed_out h8).symm.trans hb
      by_cases h10 : W.keeps l b
      · cases (handed_in h10).symm.trans h9
      · exact .inr ((handed_out h10).symm.trans h9)
  have hstay : ∀ b, ¬ InWord (B.ring l).front b → ¬ W.keeps l b →
      handed (handed B.own (W.keeps l) none) (InWord (B.ring l).front) (some k) b = B.own b :=
    fun b h8 h9 => (handed_out h8).trans (handed_out h9)
  have hfree : ∀ b, ¬ InWord (B.ring l).front b → W.keeps l b →
      handed (handed B.own (W.keeps l) none) (InWord (B.ring l).front) (some k) b = none :=
    fun b h8 h9 => (handed_out h8).trans (handed_in h9)
  refine ⟨?_, ?_, ?_, ?_, h.atom, turned ?_ fun l' hll hl => ?_⟩
  · intro b j hb hj i hi hh
    rcases hown b j hb with ⟨h8, rfl⟩ | h8
    · have h9 : tr.actor i = some j ∨ Knows tr img (n + 1) j i := by
        rcases q.before j _ h3.behind b h8 i hi hh with h9 | h9 | ⟨_, h9⟩ | ⟨_, j', h9⟩
        · exact .inl h9
        · exact .inr h9
        · exact .inr ((q.left i h9).2.2 h4 j m h3)
        · exact absurd (first_one h3 h9).2 (hne m List.mem_cons_self)
      exact h9.imp id fun h9 => ⟨h9, fun s hs => (none_in h6 hs).elim⟩
    · exact h.own b j h8 hj i hi hh
  · intro b j hb
    rcases hown b j hb with ⟨_, rfl⟩ | h8
    · exact .inl hk
    · exact h.owner b j h8
  · intro b j e hb hj
    rcases hown b j hb with ⟨_, rfl⟩ | h8
    · exact absurd hk hj
    · exact h.ended b j e h8 hj
  · intro j s hj
    obtain ⟨a1, a2, a3, a4⟩ := h.pend j s hj
    refine ⟨a1, a2, a3, fun b hh => (hstay b (fun h8 => ?_) fun h8 => ?_).trans (a4 b hh)⟩
    · cases (hfront.2 b h8).symm.trans (a4 b hh)
    · cases (h7 b h8).symm.trans (a4 b hh)
      exact none_in h6 hj
  · rw [h5]
    refine ⟨?_, (List.nodup_cons.mp honce).2, ?_, ?_, fun h8 => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      have h8 := q.node w (hsub w hw)
      refine ⟨h8.1, fun b hb => (hstay b (fun h9 => hne w hw (word_same hb h9)) fun h9 => ?_).trans (h8.2 b hb)⟩
      exact W.keeps_node l l w b h9 h8.1 hb
    · have h8 := q.one
      rw [h5] at h8
      exact (List.nodup_cons.mp h8).2
    · exact fun e he => q.live e (h5 ▸ List.mem_cons_of_mem _ he)
    · cases h8
    · intro b hb _
      exact ⟨hfree b (W.keeps_node l l _ b hb hfront.1) hb,
        fun i hi hh => .inr ⟨n, rfl, hs b (h7 b hb) i hi hh⟩⟩
    · intro b hb
      refine ⟨(hstay b (fun h8 => ?_) fun h8 => W.keeps_tail l l b h8 hb).trans (q.tail b hb).1, (q.tail b hb).2⟩
      exact W.node_tail l l (word_same h8 hb ▸ hfront.1)
    · exact fun e he => q.mine e (h5 ▸ List.mem_cons_of_mem _ he)
    · intro j p hp b hb i hi hh
      have h8 : (B.ring l).Behind j p := by
        have h9 := behind_leave (f := (B.ring l).front) (k := k) (h' := (B.ring l).held) (o' := (B.ring l).left)
          (s' := (B.ring l).shared) hp
        rw [List.tail_cons, ← h5] at h9
        exact h9
      rcases q.before j p h8 b hb i hi hh with h9 | h9 | ⟨h9, _⟩ | ⟨h9, j', h10⟩
      · exact .inl h9
      · exact .inr (.inl h9)
      · exact absurd h9 (hne p hp.node)
      · exact .inr (.inr (.inl ⟨(first_one h3 h10).2.symm, hx.symm.trans h9⟩))
    · intro p hp b hb i hi hh
      have h8 : (B.ring l).nodes.getLast? = some p := by
        rw [Ring.nodes, h5]
        exact List.getLast?_cons_cons.trans hp
      rcases q.last p h8 b hb i hi hh with h9 | h9 | ⟨h9, _⟩ | ⟨h9, j', h10⟩
      · exact .inl h9
      · exact .inr (.inl h9)
      · exact absurd h9 (hne p (List.mem_of_getLast? hp))
      · exact .inr (.inr (.inl ⟨(first_one h3 h10).2.symm, hx.symm.trans h9⟩))
    · intro r hr
      cases hr
      exact ⟨Nat.lt_succ_self n, ⟨k, h1⟩, fun h8 => by cases h8⟩
  · have q' := h.ring l' hl
    rw [show (if l' = l then some n else none) = none from if_neg hll] at q'
    refine q'.turn (fun b hb h8 => (hstay b (fun h9 => ?_) fun h9 => ?_).trans h8) q'.live fun i hi => hi
    · rcases hb with ⟨w, hw, hb⟩ | hb | hb
      · exact hll (W.node_one l' l _ (word_same hb h9 ▸ (q'.node w hw).1) hfront.1)
      · exact W.node_tail l l' (word_same h9 hb ▸ hfront.1)
      · exact W.keeps_node l' l _ b hb hfront.1 h9
    · rcases hb with ⟨w, hw, hb⟩ | hb | hb
      · exact W.keeps_node l l' w b h9 (q'.node w hw).1 hb
      · exact W.keeps_tail l l' b h9 hb
      · exact hll (W.keeps_one l' l b hb h9)

end Gabbro.Core.S.Ledger
