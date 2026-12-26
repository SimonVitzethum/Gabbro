module

public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Script
public import Core.Lang.M0a.Proofs.Image.Forward.Rooms

/-
  The rooms of one context along its lines (`Handy`): each has a handle of its own that names no place of a lock, so
  what the checker counted behind the handles bounds them, and they lie apart in the slots the placement uses.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- The rooms at the line `u` have handles, whose words are at most `M`, and lie apart in slots. -/
structure Handy (I : Img) (M : Nat) (u : Mid) : Prop where
  named : ∀ a, I.cell a ≠ none → u.regs.arr a ≠ none → u.regs.key a = true
  hand : ∃ as : List Nat, as.Nodup ∧ u.rooms.Perm (as.map fun a => (u.base a, wordsOf u.regs a)) ∧
    (∀ a ∈ as, u.regs.key a = false ∧ u.regs.arr a ≠ none) ∧ u.regs.pages as ≤ M
  off : u.rooms.Pairwise Off
  some_ : ∀ r ∈ u.rooms, 0 < r.2
  placed : Memory.Placed 512 29 u.rooms

variable {I : Img} {M : Nat} {u v : Mid} {R V : Regs} {B B' : Nat → Nat} {L L' : List (Nat × Nat)}
  {a : Atom} {k : KCode}
  {K : List KCode} {ev : List Exchange} {c b : Nat}

theorem pages_eq (R : Regs) (l : List Nat) : R.pages l = (l.map fun a => wholePages (wordsOf R a)).sum := by
  refine congrArg List.sum (List.map_congr_left fun a _ => congrArg wholePages ?_)
  rw [wordsOf]
  cases R.arr a <;> rfl

/-- A line that leaves the rooms, and the words of each handle that has one. -/
theorem Handy.same (h : Handy I M u) (hb : v.base = u.base) (hr : v.rooms = u.rooms)
    (h1 : ∀ a, I.cell a ≠ none → v.regs.arr a ≠ none → v.regs.key a = true)
    (h2 : ∀ a, u.regs.key a = false → u.regs.arr a ≠ none → v.regs.key a = false ∧ v.regs.arr a ≠ none ∧
      wordsOf v.regs a = wordsOf u.regs a) : Handy I M v := by
  obtain ⟨as, g1, g2, g3, g4⟩ := h.hand
  have g5 : ∀ a ∈ as, wordsOf v.regs a = wordsOf u.regs a := fun a ha => (h2 a (g3 a ha).1 (g3 a ha).2).2.2
  refine ⟨h1, ⟨as, g1, ?_, fun a ha => ?_, ?_⟩, by rw [hr]; exact h.off, by rw [hr]; exact h.some_,
    by rw [hr]; exact h.placed⟩
  · rw [hr, hb, List.map_congr_left fun a ha => by rw [g5 a ha]]
    exact g2
  · exact let ⟨h3, h4, _⟩ := h2 a (g3 a ha).1 (g3 a ha).2; ⟨h3, h4⟩
  · rw [pages_eq] at g4 ⊢
    rwa [List.map_congr_left fun a ha => by rw [g5 a ha]]

/-- Registers with the same arrays. -/
theorem Handy.regs (h : Handy I M u) (hb : v.base = u.base) (hr : v.rooms = u.rooms) (h1 : v.regs.arr = u.regs.arr)
    (h2 : v.regs.key = u.regs.key) : Handy I M v :=
  h.same hb hr (by rw [h1, h2]; exact h.named) fun a h3 h4 => by
    rw [h1, h2, wordsOf, h1]
    exact ⟨h3, h4, rfl⟩

theorem setArr_other {x y : Nat} {ws : Option (List Nat)} (h : y ≠ x) :
    (R.setArr x ws).arr y = R.arr y ∧ (R.setArr x ws).key y = R.key y := by
  refine ⟨if_neg h, ?_⟩
  cases ws with
  | some _ => rfl
  | none =>
    show (if _ then upd R.key x false else R.key) y = _
    split
    · exact if_neg h
    · rfl

/-- A handle register that names no array of its own gets one with its name, or none. -/
theorem Handy.over {x : Nat} (h : Handy I M ⟨R, B, L, .atom a k, K, false⟩) (h1 : R.key x = true ∨ R.arr x = none)
    (h2 : V.arr x ≠ none → V.key x = true) (hv : ∀ y, y ≠ x → V.arr y = R.arr y ∧ V.key y = R.key y) :
    Handy I M ⟨V, B, L, k, K, false⟩ := by
  refine h.same rfl rfl (fun a h3 h4 => ?_) fun a h3 h4 => ?_
  · by_cases ha : a = x
    · subst ha
      exact h2 h4
    · exact (hv a ha).2.trans (h.named a h3 fun h5 => h4 ((hv a ha).1.trans h5))
  · have ha : a ≠ x := fun he => by
      subst he
      exact h1.elim (fun h => nomatch h3.symm.trans h) h4
    dsimp only at h3 h4 ⊢
    rw [wordsOf, wordsOf, (hv a ha).1, (hv a ha).2]
    exact ⟨h3, h4, rfl⟩

/-- A handle register loses what it had. -/
theorem Handy.none_ {x : Nat} (h : Handy I M ⟨R, B, L, .atom a k, K, false⟩) (h1 : R.key x = true ∨ R.arr x = none)
    (hv : V.arr = (R.setArr x none).arr) (hv' : V.key = (R.setArr x none).key) : Handy I M ⟨V, B, L, k, K, false⟩ :=
  h.over h1 (fun h2 => absurd ((congrFun hv x).trans (if_pos rfl)) h2) fun y hy => by
    rw [hv, hv']
    exact setArr_other hy

/-- A new room behind an empty handle register. -/
theorem Handy.room {g s w : Nat} (h : Handy I M ⟨R, B, L, .atom a k, K, false⟩) (hi : InHand M c (.allocS g s w) R)
    (hc : I.cell g = none) (h1 : ∀ c ∈ L, Off (b, R.num w) c)
    (h2 : R.num w ≠ 0) (h3 : Memory.Placed 512 29 [(b, R.num w)]) :
    Handy I M ⟨(R.setArr g (some (List.replicate (R.num w) 0))).set s 1, upd B g b, (b, R.num w) :: L, k, K,
      false⟩ := by
  obtain ⟨⟨h4, h5⟩, h6⟩ := hi
  obtain ⟨as, g1, g2, g3, g4⟩ := h.hand
  have ne : ∀ a ∈ as, a ≠ g := fun a ha he => (g3 a ha).2 (by rw [he]; exact h4)
  have hw : ∀ a ∈ as, wordsOf ((R.setArr g (some (List.replicate (R.num w) 0))).set s 1) a = wordsOf R a := fun a ha =>
    congrArg (fun x : Option (List Nat) => (x.getD []).length) (setArr_other (ne a ha)).1
  have hg : wordsOf ((R.setArr g (some (List.replicate (R.num w) 0))).set s 1) g = R.num w := by
    show (Option.getD (if g = g then _ else _) []).length = _
    rw [if_pos rfl]
    exact List.length_replicate
  refine ⟨fun a h7 h8 => ?_, ⟨g :: as, List.nodup_cons.mpr ⟨fun hm => ne g hm rfl, g1⟩, ?_, fun a ha => ?_, ?_⟩,
    List.pairwise_cons.mpr ⟨h1, h.off⟩, fun r hr => ?_, fun r hr => ?_⟩
  · have ha : a ≠ g := fun he => h7 (by rw [he]; exact hc)
    exact h.named a h7 fun h9 => h8 ((setArr_other ha).1.trans h9)
  · show List.Perm _ ((upd B g b g, _) :: _)
    rw [hg, show upd B g b g = b from if_pos rfl]
    refine .cons _ ?_
    have h7 : (as.map fun a => (upd B g b a, wordsOf ((R.setArr g (some (List.replicate (R.num w) 0))).set s 1) a)) =
        as.map fun a => (B a, wordsOf R a) :=
      List.map_congr_left fun a ha => by rw [hw a ha, show upd B g b a = B a from if_neg (ne a ha)]
    exact h7 ▸ g2
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨h6, fun h => nomatch (if_pos rfl).symm.trans h⟩
    · have := setArr_other (R := R) (ws := some (List.replicate (R.num w) 0)) (ne a ha)
      exact ⟨this.2.trans (g3 a ha).1, fun h => (g3 a ha).2 (this.1.symm.trans h)⟩
  · have := h5 as g1
    rw [pages_eq] at this ⊢
    rw [List.map_cons, List.sum_cons, hg, List.map_congr_left fun a ha => by rw [hw a ha], Nat.add_comm]
    exact this
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact Nat.pos_of_ne_zero h2
    · exact h.some_ r hr
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact h3 _ (.head _)
    · exact h.placed r hr

/-- A room ends with its handle. -/
theorem Handy.drop {g : Nat} {ws : List Nat} (h : Handy I M ⟨R, B, L, .atom a k, K, false⟩) (h1 : R.arr g = some ws)
    (h2 : (B g, ws.length) ∈ L) : Handy I M ⟨R.setArr g none, B, L.erase (B g, ws.length), k, K, false⟩ := by
  obtain ⟨as, g1, g2, g3, g4⟩ := h.hand
  dsimp only at g2 g3 g4
  have hf : (B g, ws.length) = (fun a => (B a, wordsOf R a)) g := by
    show _ = (B g, wordsOf R g)
    rw [wordsOf, h1]
    rfl
  -- the handle is one of those with a room
  obtain ⟨x, hx, hx'⟩ := List.mem_map.mp (g2.subset h2)
  have hn : L.Nodup := h.off.imp_of_mem fun {c d} hc _ ho he => by
    subst he
    have h3 := h.some_ c hc
    rcases ho with ho | ho <;> exact Nat.not_lt_of_le ho (Nat.lt_add_of_pos_right h3)
  have hinj := List.inj_on_of_nodup_map (g2.nodup_iff.mp hn)
  have ne : ∀ a ∈ as.erase x, a ≠ g := fun a ha he => by
    subst he
    obtain ⟨h3, h4⟩ := g1.mem_erase_iff.mp ha
    exact h3 (hinj h4 hx (hf.symm.trans hx'.symm))
  have hw : ∀ a ∈ as.erase x, wordsOf (R.setArr g none) a = wordsOf R a := fun a ha =>
    congrArg (fun x : Option (List Nat) => (x.getD []).length) (setArr_other (ne a ha)).1
  refine ⟨fun a h3 h4 => ?_, ⟨as.erase x, g1.erase x, ?_, fun a ha => ?_, ?_⟩, h.off.sublist List.erase_sublist,
    fun r hr => h.some_ r (List.mem_of_mem_erase hr), h.placed.sub List.erase_subset⟩
  · dsimp only at h4 ⊢
    by_cases ha : a = g
    · subst ha
      exact absurd (if_pos rfl) h4
    · rw [(setArr_other ha).1] at h4
      rw [(setArr_other ha).2]
      exact h.named a h3 h4
  · have h3 := g2.trans ((List.perm_cons_erase hx).map _)
    have h4 := h3.erase (B g, ws.length)
    rw [List.map_cons, hx', List.erase_cons_head] at h4
    dsimp only
    rw [List.map_congr_left fun a ha => by rw [hw a ha]]
    exact h4
  · dsimp only
    obtain ⟨h3, h4⟩ := g3 a (List.mem_of_mem_erase ha)
    rw [(setArr_other (ne a ha)).1, (setArr_other (ne a ha)).2]
    exact ⟨h3, h4⟩
  · rw [pages_eq] at g4 ⊢
    dsimp only
    rw [List.map_congr_left fun a ha => by rw [hw a ha]]
    rw [((List.perm_cons_erase hx).map _).sum_nat, List.map_cons, List.sum_cons] at g4
    exact Nat.le_trans (Nat.le_add_left _ _) g4

/-- **The rooms after an instruction line.** -/
theorem Handy.next (h : Handy I M ⟨R, B, L, .atom a k, K, false⟩) (hd : a.Does R ev V) (hi : InHand M c a R)
    (hc : ∀ g s w, a = .allocS g s w → I.cell g = none)
    (hb : ∀ n, ev = [.room n true] → Memory.Placed 512 29 [(b, n)])
    (hs : Stored I b ⟨R, B, L, .atom a k, K, false⟩ ⟨V, B', L', k, K, false⟩) :
    Handy I M ⟨V, B', L', k, K, false⟩ := by
  rcases hs with ⟨h1, h2, h3, h0⟩ | ⟨e, h1, h2, h3⟩
  · dsimp only at h1 h2 h0
    subst h1 h2
    cases hd with
    | load => exact h.regs rfl rfl rfl rfl
    | @store g i w ws h4 h5 =>
      refine h.same rfl rfl (fun a h6 h7 => ?_) fun a h6 h7 => ?_
      · by_cases ha : a = g
        · subst ha
          exact h.named a h6 (by show R.arr a ≠ none; rw [h4]; exact nofun)
        · exact h.named a h6 (fun h8 => h7 ((if_neg ha).trans h8))
      · by_cases ha : a = g
        · subst ha
          have h8 : (upd R.arr a (some (ws.set (R.num i) (R.num w)))) a = some (ws.set (R.num i) (R.num w)) :=
            if_pos rfl
          refine ⟨h6, (fun h9 => nomatch h8.symm.trans h9), ?_⟩
          show ((upd R.arr a (some (ws.set (R.num i) (R.num w))) a).getD []).length = ((R.arr a).getD []).length
          rw [h8, h4]
          exact List.length_set
        · refine ⟨h6, fun h9 => h7 ((if_neg ha).symm.trans h9), ?_⟩
          exact congrArg (fun x : Option (List Nat) => (x.getD []).length) (if_neg ha)
    | granted h4 => exact nomatch (if_pos rfl).symm.trans (h0 _ _ _ _ rfl)
    | refused h4 => exact h.none_ (.inr hi.1.1) rfl rfl
    | @free g ws h4 =>
      exact h.none_ (.inl (h.named g (h3 g k rfl) (by show R.arr g ≠ none; rw [h4]; exact nofun))) rfl rfl
    | send | ask | take | present | payload | assert => exact h.regs rfl rfl rfl rfl
    | more hd =>
      cases hd with
      | started | notStarted | join | mark | require | share => exact h.regs rfl rfl rfl rfl
      | @lock l n w h4 h5 h6 =>
        cases w with
        | none => exact h.regs rfl rfl rfl rfl
        | some v => exact h.over (x := l) (.inl h6.1.symm) (fun _ => h6.1.symm) fun y hy => ⟨if_neg hy, rfl⟩
      | @unlock l w h4 h5 =>
        cases w with
        | none => exact h.regs rfl rfl rfl rfl
        | some v => exact h.over (x := l) (.inl h5.1) (fun h => absurd (if_pos rfl) h) fun y hy => ⟨if_neg hy, rfl⟩
      | @placed l s w h4 h5 h6 h7 =>
        exact h.over (x := l) (.inr hi.1.1) (fun _ => if_pos rfl) fun y hy => ⟨if_neg hy, if_neg hy⟩
      | notPlaced h4 h5 h6 h7 => exact h.none_ (.inr hi.1.1) rfl rfl
      | pick h4 h5 h6 =>
        exact h.same rfl rfl (fun a _ h7 => absurd (h6 a) h7) fun a _ h7 => absurd (h6 a) h7
      | @give l c h4 h5 h6 =>
        exact h.over (x := l) (.inl h4) (fun h => absurd h6 h) fun y hy => ⟨rfl, if_neg hy⟩
  · generalize hv : (⟨V, B', L', k, K, false⟩ : Mid) = v at h1
    cases h1 with
    | @room _ _ _ g s w _ _ b' h4 h5 h6 =>
      cases h2 _ _ rfl
      injection hv with q1 q2 q3
      subst q2 q3
      cases hd with
      | granted h7 => exact h.room hi (hc _ _ _ rfl) h5 h4 (hb _ rfl)
      | refused h7 =>
        have := (if_pos rfl).symm.trans ((congrFun (congrArg Regs.arr q1) g).trans (if_pos rfl))
        exact nomatch this
    | noRoom h4 =>
      cases hv
      exact h.none_ (.inr hi.1.1) rfl rfl
    | drop h4 =>
      cases hv
      exact h.drop h4 (h3 _ _ rfl)
    | send | ask | take | held =>
      cases hv
      exact h.regs rfl rfl rfl rfl

end Gabbro.Core.Lang.M0a.OnS.Forward
