module

public import Core.Lang.M0a.Proofs.Image.Several.Touched

/-
  What the books keep, over the deeds of threads outside every queue: a start, an end, a wait for an end, a crash, and
  sharing a lock.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {tr : STrace} {img : SImage} {W : Sites} {B B' : Book} {g : Ring} {b e i j k l m n p t w : Nat}

theorem handed_in {own : Nat → Option Nat} {P : Nat → Prop} {o : Option Nat} (h : P b) : handed own P o b = o :=
  if_pos h

theorem handed_out {own : Nat → Option Nat} {P : Nat → Prop} {o : Option Nat} (h : ¬ P b) :
    handed own P o b = own b := if_neg h

theorem none_in {s : Nat} {l : List Nat} (h : l = []) (hs : s ∈ l) : False := by
  rw [h] at hs
  cases hs

/-- What thread `k` alone owned when it left its buffer empty, it knows, and the step after which it knows it. -/
theorem Settled.known (h : Settled tr img n k B) (hn : tr.thread n = some k) (hb : B.own b = some k) (hi : i < n + 1)
    (hh : Hits tr img i b) : ∀ j, n + 1 ≤ j + 1 → tr.thread j = some k → i = j ∨ SHb tr img i j := by
  intro j hj h1
  rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hj) with rfl | h2
  · exact h b hb i hi hh
  · exact .inr (Knows.of_step (h b hb i hi hh) hn j h2 h1)

/-- The queues after one lock changed its own: that of the lock, and those of the others. -/
theorem turned {x : Nat → Option Nat} {own : Nat → Option Nat} {pend : Nat → List Nat}
    (h1 : Queued tr img W n (B.turn l g own pend) (x l) l g)
    (h2 : ∀ l', l' ≠ l → (B.ring l').shared = true →
      Queued tr img W n (B.turn l g own pend) (x l') l' (B.ring l')) (l' : Nat)
    (hl : ((B.turn l g own pend).ring l').shared = true) :
    Queued tr img W n (B.turn l g own pend) (x l') l' ((B.turn l g own pend).ring l') := by
  by_cases hll : l' = l
  · subst hll
    rw [show (B.turn l' g own pend).ring l' = g from if_pos rfl]
    exact h1
  · rw [show (B.turn l g own pend).ring l' = B.ring l' from if_neg hll] at hl ⊢
    exact h2 l' hll hl

theorem opened_ring {Q : Nat → Prop} {pend : Nat → List Nat} (h : Q l) :
    (B.opened W Q pend).ring l = { B.ring l with shared := true } := if_pos h

theorem opened_other {Q : Nat → Prop} {pend : Nat → List Nat} (h : ¬ Q l) :
    (B.opened W Q pend).ring l = B.ring l := if_neg h

/-- The only thread shares the locks `Q` it has made ready. -/
theorem Ordered.share {pend : Nat → List Nat} {Q : Nat → Prop}
    (h : Ordered tr img W (n + 1) { B with pend := pend } fun _ => none)
    (hs : Settled tr img n k B) (hn : tr.thread n = some k) (ha : ∀ j, B.live j ↔ j = k)
    (h2 : ∀ l, Q l → (B.ring l).Unused ∧ W.node l (B.ring l).front)
    (h6 : ∀ b, OfLocks W Q (fun l => (B.ring l).front) b → B.own b = some k) (h7 : pend k = []) :
    Ordered tr img W (n + 1) (B.opened W Q pend) fun _ => none := by
  generalize hP : OfLocks W Q (fun l => (B.ring l).front) = P at h6
  have hown : (B.opened W Q pend).own = handed B.own P none := by rw [← hP]; rfl
  have hold : ∀ b j, handed B.own P none b = some j → B.own b = some j := by
    intro b j hb
    by_cases h8 : P b
    · cases (handed_in h8).symm.trans hb
    · exact (handed_out h8).symm.trans hb
  have hnone : ∀ b, B.own b = none → handed B.own P none b = none := by
    intro b hb
    by_cases h8 : P b
    · exact handed_in h8
    · exact (handed_out h8).trans hb
  have hcom : ∀ b, P b → ∀ i < n + 1, Hits tr img i b → Common tr img (B.opened W Q pend) (n + 1) i :=
    fun b hb i hi hh j hj => by
      cases (ha j).mp hj
      exact hs.known hn (h6 b hb) hi hh
  refine ⟨fun b j hb => h.own b j (hold b j (hown ▸ hb)), fun b j hb => h.owner b j (hold b j (hown ▸ hb)),
    fun b j e hb => h.ended b j e (hold b j (hown ▸ hb)), fun j s hj => ?_, h.atom, fun l hl => ?_⟩
  · obtain ⟨_, _, h8, _⟩ := h.pend j s hj
    cases (ha j).mp h8
    exact (none_in h7 hj).elim
  by_cases hq : Q l
  · obtain ⟨⟨_, h1, h3, h4⟩, h5⟩ := h2 l hq
    have hin : ∀ b, InWord (W.tail l) b ∨ InWord (B.ring l).front b ∨ W.keeps l b → P b :=
      fun b hb => hP ▸ ⟨l, hq, hb⟩
    have hgone : ∀ b, P b → (B.opened W Q pend).own b = none := fun b hb => by rw [hown]; exact handed_in hb
    rw [opened_ring hq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rw [Ring.nodes, h1] at hw
      cases List.mem_singleton.mp hw
      exact ⟨h5, fun b hb => hgone b (hin b (.inr (.inl hb)))⟩
    · rw [Ring.nodes, h1]
      exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
    · rw [h1]
      exact List.nodup_nil
    · intro e he
      rw [h1] at he
      cases he
    · intro h8
      cases h3.symm.trans h8
    · intro b hb _
      have h8 := hin b (.inr (.inr hb))
      exact ⟨hgone b h8, fun i hi hh => .inl (hcom b h8 i hi hh)⟩
    · intro b hb
      have h8 := hin b (.inl hb)
      exact ⟨hgone b h8, fun i hi hh => .inr (hcom b h8 i hi hh)⟩
    · intro e he
      rw [h1] at he
      cases he
    · rintro j p ⟨l₁, m, l₂, h8, _⟩
      rw [h1] at h8
      cases l₁ <;> cases h8
    · intro p hp b hb i hi hh
      rw [Ring.nodes, h1] at hp
      cases hp
      exact .inr (.inl (hcom b (hin b (.inr (.inl hb))) i hi hh))
    · intro r hr
      cases h4.symm.trans hr
  · rw [opened_other hq] at hl ⊢
    exact (h.ring l hl).turn (fun b _ hb => by rw [hown]; exact hnone b hb) (h.ring l hl).live fun i hi => hi

/-- A new thread starts with the bytes `P`. -/
theorem Ordered.start {pend : Nat → List Nat} {P : Nat → Prop}
    (h : Ordered tr img W (n + 1) { B with pend := pend } fun _ => none)
    (hs : Settled tr img n k B) (hq : Quits tr n k) (ht : tr.starts n t) (hk : B.live k) (h1 : ¬ B.live t)
    (h2 : ∀ b, P b → B.own b = some k)
    (h4 : ∀ b, B.own b ≠ some t) (h5 : pend k = []) (h6 : pend t = []) :
    Ordered tr img W (n + 1) { B with own := handed B.own P (some t), pend := pend, live := fun j => B.live j ∨ j = t }
      fun _ => none := by
  have hold : ∀ b j, handed B.own P (some t) b = some j → P b ∧ j = t ∨ B.own b = some j ∧ j ≠ t := by
    intro b j hb
    by_cases h8 : P b
    · cases (handed_in h8).symm.trans hb
      exact .inl ⟨h8, rfl⟩
    · have h9 := (handed_out h8).symm.trans hb
      exact .inr ⟨h9, fun h => h4 b (h ▸ h9)⟩
  refine ⟨?_, ?_, ?_, ?_, h.atom, fun l hl => ?_⟩
  · intro b j hb hj i hi hh
    rcases hold b j hb with ⟨h8, rfl⟩ | ⟨h8, h9⟩
    · refine .inr ⟨.of_start (hs b (h2 b h8) i hi hh) hq ht, fun s hs => ?_⟩
      exact (none_in h6 hs).elim
    · exact h.own b j h8 (hj.resolve_right h9) i hi hh
  · intro b j hb
    rcases hold b j hb with ⟨_, h9⟩ | ⟨h8, _⟩
    · exact .inl (.inr h9)
    · exact (h.owner b j h8).imp .inl id
  · intro b j e hb hj
    rcases hold b j hb with ⟨_, h9⟩ | ⟨h8, _⟩
    · exact absurd (.inr h9) hj
    · exact h.ended b j e h8 fun h9 => hj (.inl h9)
  · intro j s hj
    obtain ⟨a1, a2, a3, a4⟩ := h.pend j s hj
    refine ⟨a1, a2, .inl a3, fun b hh => (handed_out fun h8 => ?_).trans (a4 b hh)⟩
    cases (h2 b h8).symm.trans (a4 b hh)
    exact (none_in h5 hj).elim
  · have q := h.ring l hl
    refine q.turn (fun b _ hb => (handed_out fun h8 => ?_).trans hb)
      (fun e he => .inl (q.live e he))
      fun i hi j hj r hr h8 => ?_
    · cases (h2 b h8).symm.trans hb
    · rcases hj with hj | rfl
      · exact hi j hj r hr h8
      · rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hr) with rfl | h9
        · cases hq.1.symm.trans h8
          exact absurd hk h1
        · exact .inr (Knows.of_start (hi k hk n (Nat.le_refl _) hq.1) hq ht r h9 h8)

/-- A thread ends outside every queue. -/
theorem Ordered.finish {pend : Nat → List Nat} (h : Ordered tr img W (n + 1) { B with pend := pend } fun _ => none)
    (hs : Settled tr img n k B) (h1 : ∀ l, ∀ e ∈ (B.ring l).line, e.1 ≠ k) (h2 : pend k = []) :
    Ordered tr img W (n + 1)
      ⟨B.own, B.ring, pend, fun j => B.live j ∧ j ≠ k, fun j => if j = k then some n else B.done j⟩ fun _ => none := by
  refine ⟨fun b j hb hj => h.own b j hb hj.1, ?_, ?_, ?_, h.atom, fun l hl => ?_⟩
  · intro b j hb
    by_cases hj : j = k
    · exact .inr ⟨n, if_pos hj⟩
    · rcases h.owner b j hb with h3 | ⟨e, h3⟩
      · exact .inl ⟨h3, hj⟩
      · exact .inr ⟨e, (if_neg hj).trans h3⟩
  · intro b j e hb hj he i hi hh
    by_cases h3 : j = k
    · subst h3
      cases (if_pos rfl).symm.trans he
      exact hs b hb i hi hh
    · exact h.ended b j e hb (fun h4 => hj ⟨h4, h3⟩) ((if_neg h3).symm.trans he) i hi hh
  · intro j s hj
    obtain ⟨a1, a2, a3, a4⟩ := h.pend j s hj
    refine ⟨a1, a2, ⟨a3, fun h3 => ?_⟩, a4⟩
    subst h3
    exact (none_in h2 hj).elim
  · have q := h.ring l hl
    exact q.turn (fun _ _ hb => hb) (fun e he => ⟨q.live e he, h1 l e he⟩)
      fun i hi j hj => hi j hj.1

/-- A thread waited for the end of another. -/
theorem Ordered.join {pend : Nat → List Nat} (h : Ordered tr img W (n + 1) { B with pend := pend } fun _ => none)
    (hn : tr.thread n = some k) (hk : B.live k) (h1 : B.done t = some e) (h2 : ¬ B.live t) (h3 : SHb tr img e n) :
    Ordered tr img W (n + 1)
      { B with own := handed B.own (fun b => B.own b = some t) (some k), pend := pend } fun _ => none := by
  have hold : ∀ b j, handed B.own (fun b => B.own b = some t) (some k) b = some j →
      B.own b = some t ∧ j = k ∨ B.own b = some j := by
    intro b j hb
    by_cases h8 : B.own b = some t
    · cases (handed_in (P := fun b => B.own b = some t) h8).symm.trans hb
      exact .inl ⟨h8, rfl⟩
    · exact .inr ((handed_out (P := fun b => B.own b = some t) h8).symm.trans hb)
  have hkeep : ∀ b j, B.live j → B.own b = some j → handed B.own (fun b => B.own b = some t) (some k) b = some j :=
    fun b j hj hb => (handed_out (P := fun b => B.own b = some t) fun h8 => by
      cases hb.symm.trans h8
      exact h2 hj).trans hb
  refine ⟨?_, ?_, ?_, ?_, h.atom, fun l hl => ?_⟩
  · intro b j hb hj i hi hh
    rcases hold b j hb with ⟨h8, rfl⟩ | h8
    · refine .inr ⟨.of_step (.inr ?_) hn, fun s hs h9 => ?_⟩
      · exact (h.ended b t e h8 h2 h1 i hi hh).elim (fun h9 => h9 ▸ h3) fun h9 => h9.trans h3
      · cases ((h.pend j s hs).2.2.2 b h9).symm.trans h8
        exact absurd hk h2
    · exact h.own b j h8 hj i hi hh
  · intro b j hb
    rcases hold b j hb with ⟨_, rfl⟩ | h8
    · exact .inl hk
    · exact h.owner b j h8
  · intro b j e' hb hj
    rcases hold b j hb with ⟨_, rfl⟩ | h8
    · exact absurd hk hj
    · exact h.ended b j e' h8 hj
  · intro j s hj
    obtain ⟨a1, a2, a3, a4⟩ := h.pend j s hj
    exact ⟨a1, a2, a3, fun b hh => hkeep b j a3 (a4 b hh)⟩
  · have q := h.ring l hl
    refine q.turn (fun b _ hb => (handed_out (P := fun b => B.own b = some t) fun h8 => ?_).trans hb)
      q.live fun i hi => hi
    cases hb.symm.trans h8

/-- Bytes become those of a thread that comes after every access of them. -/
theorem Ordered.gain {pend : Nat → List Nat} {P : Nat → Prop}
    (h : Ordered tr img W (n + 1) { B with pend := pend } fun _ => none) (hn : tr.thread n = some k) (hk : B.live k)
    (h1 : ∀ b, P b → (∀ i < n + 1, Hits tr img i b → i = n ∨ SHb tr img i n) ∧ ∀ j, ∀ s ∈ pend j, ¬ Hits tr img s b)
    (h2 : ∀ l b, (B.ring l).shared = true →
      (∃ w ∈ (B.ring l).nodes, InWord w b) ∨ InWord (W.tail l) b ∨ W.keeps l b → ¬ P b) :
    Ordered tr img W (n + 1) { B with own := handed B.own P (some k), pend := pend } fun _ => none := by
  have hold : ∀ b j, handed B.own P (some k) b = some j → P b ∧ j = k ∨ B.own b = some j := by
    intro b j hb
    by_cases h8 : P b
    · cases (handed_in h8).symm.trans hb
      exact .inl ⟨h8, rfl⟩
    · exact .inr ((handed_out h8).symm.trans hb)
  refine ⟨?_, ?_, ?_, ?_, h.atom, fun l hl => ?_⟩
  · intro b j hb hj i hi hh
    rcases hold b j hb with ⟨h8, rfl⟩ | h8
    · exact .inr ⟨.of_step ((h1 b h8).1 i hi hh) hn, fun s hs h9 => absurd h9 ((h1 b h8).2 j s hs)⟩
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
    exact ⟨a1, a2, a3, fun b hh => (handed_out fun h8 => (h1 b h8).2 j s hj hh).trans (a4 b hh)⟩
  · have q := h.ring l hl
    exact q.turn (fun b hb h8 => (handed_out (h2 l b hl hb)).trans h8) q.live fun i hi => hi

/-- Bytes no buffer holds a store of become nobody's. -/
theorem Ordered.lose {pend : Nat → List Nat} {P : Nat → Prop}
    (h : Ordered tr img W (n + 1) { B with pend := pend } fun _ => none)
    (h1 : ∀ j, ∀ s ∈ pend j, ∀ b, P b → ¬ Hits tr img s b) :
    Ordered tr img W (n + 1) { B with own := handed B.own P none, pend := pend } fun _ => none := by
  have hold : ∀ b j, handed B.own P none b = some j → B.own b = some j := by
    intro b j hb
    by_cases h8 : P b
    · cases (handed_in h8).symm.trans hb
    · exact (handed_out h8).symm.trans hb
  refine ⟨fun b j hb => h.own b j (hold b j hb), fun b j hb => h.owner b j (hold b j hb),
    fun b j e hb => h.ended b j e (hold b j hb), fun j s hj => ?_, h.atom, fun l hl => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h.pend j s hj
    exact ⟨a1, a2, a3, fun b hh => (handed_out fun h8 => h1 j s hj b h8 hh).trans (a4 b hh)⟩
  · have q := h.ring l hl
    refine q.turn (fun b _ h8 => ?_) q.live fun i hi => hi
    by_cases h9 : P b
    · exact handed_in h9
    · exact (handed_out h9).trans h8

/-- After a crash everything before it comes before everything after it. -/
theorem crash_lt {s : SState} (h : tr[n]? = some (s, .crash)) (hi : i ≤ n) (hj : n < j) : SHb tr img i j :=
  (BareHb.broken (Nat.lt_of_le_of_lt hi hj) fun hu => (hu n s hi (Nat.le_of_lt hj)).1 h).full

/-- A crash: everything begins again. -/
theorem Ordered.crash {s : SState} (ha : ∀ i < n + 1, ∀ y ∈ tr.touches img i, y.atomic = true → y.len = 8 ∧
      ∃ w, y.addr = 8 * w) (h : tr[n]? = some (s, .crash))
    (h1 : ∀ l, (B'.ring l).shared = false) (h2 : ∀ k, B'.pend k = [])
    (h4 : ∀ b k, B'.own b = some k → B'.live k) : Ordered tr img W (n + 1) B' fun _ => none := by
  refine ⟨fun b k _ _ i hi _ => .inr ⟨fun j hj _ => crash_lt h (Nat.le_of_lt_succ hi) hj, fun s hs => ?_⟩,
    fun b k hb => .inl (h4 b k hb), fun b k _ hb hk => absurd (h4 b k hb) hk, fun k s hs => ?_, ha, fun l hl => ?_⟩
  · rw [h2 k] at hs
    cases hs
  · rw [h2 k] at hs
    cases hs
  · rw [h1 l] at hl
    cases hl

end Gabbro.Core.S.Ledger
