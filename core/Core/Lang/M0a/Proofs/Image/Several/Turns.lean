module

public import Core.Lang.M0a.Proofs.Image.Several.Deeds

/-
  What the books keep where a queue changes: a thread enters (`Ordered.enter`), the first takes the lock
  (`Ordered.take`), and its holder leaves (`Ordered.leave`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {tr : STrace} {img : SImage} {W : Sites} {B B' : Book} {g : Ring} {b e i j k l m n p t w : Nat}

/-- Who is the first of a queue in use, was it before another entered. -/
theorem first_enter {r : List Nat} {f : Nat} {h h' : Bool} {o o' : Option Nat} (hr : r ≠ [])
    (hf : Ring.First ⟨f, r ++ [k], h, o⟩ j) : Ring.First ⟨f, r, h', o'⟩ j := by
  obtain ⟨l₁, h1⟩ := hf
  change r ++ [k] = _ at h1
  cases r with
  | nil => exact absurd rfl hr
  | cons a r => cases h1; exact ⟨r, rfl⟩

/-- A thread enters the queue. -/
theorem Ordered.enter {pend : Nat → List Nat} (h : Ordered tr img W (n + 1) { B with pend := pend }) (hk : B.live k)
    (h1 : k ∉ (B.ring l).line) (h2 : (B.ring l).line.length + 1 < 2 ^ 64) :
    Ordered tr img W (n + 1) (B.turn l { B.ring l with line := (B.ring l).line ++ [k] } B.own pend) := by
  have q := h.ring l
  refine ⟨h.own, h.owner, h.ended, h.pend, h.atom, turned ⟨?_, ?_, fun _ => ?_, ?_, q.free, q.words, fun r hr => ?_⟩
    fun l' _ => (h.ring l').turn (fun _ _ hb => hb) (h.ring l').live fun _ hi => hi⟩
  · refine List.nodup_append.mpr ⟨q.one, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha c hc hac
    cases List.mem_singleton.mp hc
    exact h1 (hac ▸ ha)
  · intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · exact q.live j hj
    · cases List.mem_singleton.mp hj
      exact hk
  · exact fun h3 => List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp h3).2
  · show ((B.ring l).line ++ [k]).length < _
    rw [List.length_append]
    exact h2
  · obtain ⟨a1, a2, a3⟩ := q.left r hr
    exact ⟨a1, a2, fun h3 j h4 => a3 h3 j (first_enter (q.used h3) h4)⟩

/-- The first in the queue takes the lock and what it keeps. -/
theorem Ordered.take {pend : Nat → List Nat} (h : Ordered tr img W (n + 1) { B with pend := pend })
    (h2 : (B.ring l).First k) (h3 : (B.ring l).held = false)
    (h4 : ∀ e, (B.ring l).left = some e → ∃ j, e < j ∧ j < n ∧ LocksAt tr img j k (W.turn l)) :
    Ordered tr img W (n + 1) (B.turn l { B.ring l with held := true } (handed B.own (W.keeps l) (some k)) pend) := by
  have q := h.ring l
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
  refine ⟨?_, ?_, ?_, ?_, h.atom, turned ?_ fun l' hll => ?_⟩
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
  · refine ⟨q.one, q.live, fun _ h8 => ?_, q.short, fun _ _ h8 => ?_, fun w b hw hb => ⟨(handed_out fun h8 =>
      W.keeps_word l l w b h8 hw hb).trans (q.words w b hw hb).1, (q.words w b hw hb).2⟩, fun r hr => ?_⟩
    · have h9 := h2.mem
      rw [show (B.ring l).line = [] from h8] at h9
      cases h9
    · cases h8
    · obtain ⟨a1, a2, _⟩ := q.left r hr
      exact ⟨a1, a2, fun _ j h8 => first_one h2 h8 ▸ hleft r hr⟩
  · refine (h.ring l').turn (fun b hb h8 => (handed_out fun h9 => ?_).trans h8) (h.ring l').live fun i hi => hi
    rcases hb with ⟨w, hw, hb⟩ | hb
    · exact W.keeps_word l l' w b h9 hw hb
    · exact hll (W.keeps_one l' l b hb h9)

/-- The holder leaves. -/
theorem Ordered.leave {pend : Nat → List Nat} (h : Ordered tr img W (n + 1) { B with pend := pend })
    (hs : Settled tr img n k B) (h1 : LocksAt tr img n k (W.turn l)) (h3 : (B.ring l).First k)
    (h7 : ∀ b, W.keeps l b → B.own b = some k) (h6 : pend k = []) :
    Ordered tr img W (n + 1) (B.turn l ⟨(B.ring l).front + 1, (B.ring l).line.tail, false, some n⟩
      (handed B.own (W.keeps l) none) pend) := by
  have q := h.ring l
  obtain ⟨rest, h5⟩ := h3
  have hold : ∀ b j, handed B.own (W.keeps l) none b = some j → B.own b = some j := by
    intro b j hb
    by_cases h8 : W.keeps l b
    · cases (handed_in h8).symm.trans hb
    · exact (handed_out h8).symm.trans hb
  refine ⟨fun b j hb => h.own b j (hold b j hb), fun b j hb => h.owner b j (hold b j hb),
    fun b j e hb => h.ended b j e (hold b j hb), ?_, h.atom, turned ?_ fun l' hll => ?_⟩
  · intro j s hj
    obtain ⟨a1, a2, a3, a4⟩ := h.pend j s hj
    refine ⟨a1, a2, a3, fun b hh => (handed_out fun h8 => ?_).trans (a4 b hh)⟩
    cases (h7 b h8).symm.trans (a4 b hh)
    exact none_in h6 hj
  · have a1 := q.one
    have a2 := q.short
    refine ⟨?_, fun j hj => q.live j (List.mem_of_mem_tail hj), nofun, ?_,
      fun b hb _ => ⟨handed_in hb, fun i hi hh => .inr ⟨n, rfl, hs b (h7 b hb) i hi hh⟩⟩,
      fun w b hw hb => ⟨(handed_out fun h8 => W.keeps_word l l w b h8 hw hb).trans (q.words w b hw hb).1,
        (q.words w b hw hb).2⟩, fun r hr => ?_⟩
    · rw [h5] at a1 ⊢
      exact (List.nodup_cons.mp a1).2
    · rw [h5] at a2 ⊢
      exact Nat.lt_of_succ_lt a2
    · cases hr
      exact ⟨Nat.lt_succ_self n, ⟨k, h1⟩, nofun⟩
  · refine (h.ring l').turn (fun b hb h8 => (handed_out fun h9 => ?_).trans h8) (h.ring l').live fun i hi => hi
    rcases hb with ⟨w, hw, hb⟩ | hb
    · exact W.keeps_word l l' w b h9 hw hb
    · exact hll (W.keeps_one l' l b hb h9)

end Gabbro.Core.S.Ledger
