module

public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Handy
public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Script

/-
  There is a place for a new room next to those of all contexts (`room_free`), since each context keeps its rooms within
  its share of the memory; and the lines no instruction shows keep the rooms in hand (`Handy.hush`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Goal

variable {I : Img} {M : Nat} {u v w : Mid} {R V : Regs} {B B' : Nat → Nat} {L L' : List (Nat × Nat)}
  {a : Atom} {k : KCode} {K : List KCode} {ev : List Exchange} {c b n : Nat}

theorem pages_some (h : 0 < n) : 512 ≤ wholePages n :=
  Nat.le_trans (Nat.le_of_eq (by rw [wholePages_eq])) (wholePages_mono h)

/-- The words of the rooms, and what a new one takes, are within the share. -/
theorem Handy.words (h : Handy I M u) (hr : n = 0 ∨ RoomFor M u.regs n) : (u.rooms.map Prod.snd).sum + n ≤ M ∧
    u.rooms.length * 512 ≤ M := by
  obtain ⟨as, h1, h2, h3, h4⟩ := h.hand
  have h5 : (u.rooms.map Prod.snd).sum ≤ u.regs.pages as := by
    rw [(h2.map _).sum_nat, pages_eq, List.map_map]
    exact sum_wholePages _ _
  constructor
  · rcases hr with rfl | hr
    · exact h5.trans h4
    · exact (Nat.add_le_add h5 (le_wholePages n)).trans (hr as h1)
  · refine Nat.le_trans ?_ h4
    rw [h2.length_eq, pages_eq, List.length_map]
    have h6 : ∀ a ∈ as, 0 < wordsOf u.regs a := fun a ha =>
      h.some_ (u.base a, wordsOf u.regs a) (h2.symm.subset (List.mem_map_of_mem ha))
    clear h1 h2 h3 h4 h5
    induction as with
    | nil => exact Nat.le_of_eq (Nat.zero_mul _)
    | cons a as ih =>
      rw [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons, Nat.add_comm]
      exact Nat.add_le_add (pages_some (h6 a (.head _))) (ih fun b hb => h6 b (.tail _ hb))

/-- Sums where one summand leaves something. -/
theorem sum_room {f M : Nat → Nat} : ∀ {cs : List Nat}, (∀ d ∈ cs, f d ≤ M d) → c ∈ cs → f c + n ≤ M c →
    (cs.map f).sum + n ≤ (cs.map M).sum
  | [], _, h, _ => absurd h List.not_mem_nil
  | d :: cs, h, h1, h2 => by
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    have rest : (cs.map f).sum ≤ (cs.map M).sum := by
      clear h1
      induction cs with
      | nil => exact Nat.le_refl _
      | cons e cs ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
        exact Nat.add_le_add (h e (.tail _ (.head _)))
          (ih fun d' hd => h d' ((List.mem_cons.mp hd).elim (fun h => h ▸ .head _) fun h => .tail _ (.tail _ h)))
    rcases List.mem_cons.mp h1 with rfl | h1
    · rw [Nat.add_right_comm]
      exact Nat.add_le_add h2 rest
    · rw [Nat.add_assoc]
      exact Nat.add_le_add (h d (.head _)) (sum_room (fun e he => h e (.tail _ he)) h1 h2)

/-- **There is a place for a new room**: apart from the rooms of all contexts and from what was loaded. -/
theorem room_free {Z : Nat → Img} {M : Nat → Nat} {L : Nat → Mid} {cs : List Nat} {loaded : List (Nat × Nat)}
    (h : ∀ d ∈ cs, Handy (Z d) (M d) (L d)) (hc : c ∈ cs) (hn : RoomFor (M c) (L c).regs n)
    (hM : (cs.map M).sum ≤ 2 ^ 38) (hl : ∀ q ∈ loaded, q.1 + q.2 ≤ 2 ^ 42) : ∃ b, Maps b n ∧
      (∀ q ∈ loaded, 8 * b + 8 * n ≤ q.1 ∨ q.1 + q.2 ≤ 8 * b) ∧
        (∀ d ∈ cs, ∀ r ∈ (L d).rooms, b + n ≤ r.1 ∨ r.1 + r.2 ≤ b) ∧ Memory.Placed 512 29 [(b, n)] := by
  have sum : ∀ f : Nat × Nat → Nat, ((cs.flatMap fun d => (L d).rooms).map f).sum =
      (cs.map fun d => ((L d).rooms.map f).sum).sum := fun f => by
    clear h hc hM
    induction cs with
    | nil => rfl
    | cons d cs ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
  have h1 : ((cs.flatMap fun d => (L d).rooms).map Prod.snd).sum + n ≤ 2 ^ 38 := by
    rw [sum]
    exact Nat.le_trans (sum_room (fun d hd => ((h d hd).words (.inl rfl)).1) hc ((h c hc).words (.inr hn)).1) hM
  have h2 : (cs.flatMap fun d => (L d).rooms).length < 2 ^ 30 := by
    have h3 : (cs.flatMap fun d => (L d).rooms).length * 512 ≤ 2 ^ 38 := by
      have h4 := sum fun _ => 512
      rw [List.map_const', List.sum_replicate_nat] at h4
      rw [h4]
      refine Nat.le_trans (sum_room (n := 0) (fun d hd => ?_) hc ?_) hM
      · rw [List.map_const', List.sum_replicate_nat]
        exact ((h d hd).words (.inl rfl)).2
      · rw [List.map_const', List.sum_replicate_nat, Nat.add_zero]
        exact ((h c hc).words (.inl rfl)).2
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h3 (Nat.lt_of_lt_of_eq
      (Nat.pow_lt_pow_right (Nat.lt_succ_self 1) (Nat.lt_succ_self 38)) (Nat.pow_add 2 30 9)))
  have h3 : Memory.Placed 512 29 (cs.flatMap fun d => (L d).rooms) := fun r hr => by
    obtain ⟨d, h4, h5⟩ := List.mem_flatMap.mp hr
    exact (h d h4).placed r h5
  obtain ⟨b, h4, ⟨h5, h6⟩, h7⟩ := room_place h3 h1 h2 hl
  exact ⟨b, h5, fun q hq => h6 q (List.mem_append_right _ hq),
    fun d hd r hr => h4 r (List.mem_flatMap.mpr ⟨d, hd, hr⟩), h7.sub fun r hr => List.mem_singleton.mp hr ▸ .head _⟩

/-- At its first line a context has no room. -/
theorem Handy.first {k : KCode} {gs : List Nat} : Handy I M (Mid.first k (Regs.begin gs)) where
  named _ _ h := absurd rfl h
  hand := ⟨[], .nil, .nil, nofun, Nat.zero_le _⟩
  off := .nil
  some_ := nofun
  placed := .nil

/-- A line that shows nothing makes no room and gives none back. -/
theorem Hush.stored (h : Hush ⟨R, B, L, .atom a k, K, false⟩ v) : Stored I b ⟨R, B, L, .atom a k, K, false⟩ v := by
  cases h with
  | pick => exact .inl ⟨rfl, rfl, nofun, nofun⟩
  | quiet h h1 =>
    cases h with
    | noRoom => exact .inl ⟨rfl, rfl, nofun, fun x s w k' h2 => by cases h2; exact if_pos rfl⟩
    | room | drop | send | take | held => exact h1.elim
    | _ => exact .inl ⟨rfl, rfl, nofun, nofun⟩

/-- A step between two lines leaves the arrays. -/
theorem Handy.quiet (h : Handy I M u) (hs : u.Step none v) (hn : ∀ a k, u.now ≠ .atom a k) : Handy I M v := by
  cases hs with
  | load | store | present | payload | stop => exact absurd rfl (hn _ _)
  | _ => exact h.regs rfl rfl rfl rfl

end Gabbro.Core.Lang.M0a.OnS.Forward
