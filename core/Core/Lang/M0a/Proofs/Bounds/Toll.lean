module

public import Core.Lang.M0a.Image.Shape
public import Core.Lang.M0a.Proofs.Place.Closed

/-
  How often the instructions of a text go back. The way back of a loop is the only one that does not lead to a later
  address, and each way through a loop passes a call or a mark the lines pay for: the look of a `poll`, the measure of a
  `while`. So the addresses are of two kinds, those behind such an instruction and the others: only a call or such a
  mark leads from the others to those behind it, and the way back starts at one of those and leaves them (`Road`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Ref

/-- The instruction is a call, or shows that a statement holds. -/
def tolls : S.SInstr × Option S.SOp → Bool
  | (.syscall, _) => true
  | (_, some (.clause _)) => true
  | _ => false

/-- What the instruction `x` at `a` leads to, where `T` tells the addresses behind a toll: it stays where it is without
    end, or goes to a later address up to `hi`, or back to one that is behind none. -/
def Edge (T : Nat → Bool) (lo hi a : Nat) (x : S.SInstr × Option S.SOp) : Prop := ∀ y ∈ x.1.succsClosed a,
  y = a ∧ x.1 = .jmp a ∨ lo ≤ y ∧ y ≤ hi ∧ (a < y ∧ (T y = true → T a = true ∨ tolls x = true) ∨ T a = true ∧
    T y = false)

/-- The code `c` at `l` goes on up to `hi`: at its start it is behind a toll only if `b` says so, and it is at its end
    if `b'` does. -/
def Road (c : SCode) (l hi : Nat) (b b' : Bool) : Prop := ∃ T : Nat → Bool, (T l = true → b = true) ∧
  (b' = true → T (l + c.length) = true) ∧ ∀ i x, c[i]? = some x → Edge T l hi (l + i) x

variable {c c₁ c₂ : SCode} {l hi m : Nat} {b b₁ b₂ : Bool}

theorem Edge.mono {T T' : Nat → Bool} {lo lo' hi' a : Nat} {x : S.SInstr × Option S.SOp} (h : Edge T lo hi a x)
    (h1 : lo' ≤ lo) (h2 : hi ≤ hi') (ha : T' a = T a) (hy : ∀ y, lo ≤ y → y ≤ hi → T' y = T y) :
    Edge T' lo' hi' a x := fun y h3 => by
  rcases h y h3 with h4 | ⟨h4, h5, h6⟩
  · exact .inl h4
  · refine .inr ⟨Nat.le_trans h1 h4, Nat.le_trans h5 h2, ?_⟩
    rw [ha, hy y h4 h5]
    exact h6

/-- Two pieces of code one behind the other. -/
theorem Road.append (h₁ : Road c₁ l (l + c₁.length) b b₁) (h₂ : Road c₂ (l + c₁.length) hi b₁ b₂)
    (hm : l + c₁.length ≤ hi) : Road (c₁ ++ c₂) l hi b b₂ := by
  obtain ⟨T, p1, p2, p3⟩ := h₁
  obtain ⟨V, q1, q2, q3⟩ := h₂
  refine ⟨fun a => if a < l + c₁.length then T a else V a, fun h => ?_, fun h => ?_, fun i x hx => ?_⟩
  · dsimp only at h
    split at h
    · exact p1 h
    · rename_i h0
      have h0 : l + c₁.length = l := by omega
      rw [h0] at q1 p2
      exact p1 (p2 (q1 h))
  · dsimp only
    rw [List.length_append, if_neg (by omega), ← Nat.add_assoc]
    exact q2 h
  · by_cases hi' : i < c₁.length
    · rw [List.getElem?_append_left hi'] at hx
      intro y hy
      dsimp only
      rw [if_pos (show l + i < l + c₁.length by omega)]
      rcases p3 i x hx y hy with h4 | ⟨h4, h5, h6⟩
      · exact .inl h4
      · refine .inr ⟨h4, Nat.le_trans h5 hm, ?_⟩
        split
        · exact h6
        · obtain rfl : y = l + c₁.length := by omega
          exact .inl ⟨by omega, fun h => h6.elim (fun h6 => h6.2 (p2 (q1 h))) fun h6 => .inl h6.1⟩
    · rw [List.getElem?_append_right (Nat.not_lt.mp hi')] at hx
      have h := q3 _ x hx
      rw [show l + c₁.length + (i - c₁.length) = l + i by omega] at h
      exact h.mono (Nat.le_add_right _ _) (Nat.le_refl _) (if_neg (by omega)) fun y h1 _ => if_neg (by omega)

/-- Code that never goes back leaves everything as it is. -/
theorem Road.ahead (h : AllAt (fun a x => ∀ y ∈ x.1.succsClosed a, y = a ∧ x.1 = .jmp a ∨ a < y ∧ y ≤ hi) l c)
    (b : Bool) : Road c l hi b b := by
  refine ⟨fun _ => b, id, id, fun i x hx y hy => ?_⟩
  rcases h.get i x hx y hy with h1 | ⟨h1, h2⟩
  · exact .inl h1
  · exact .inr ⟨by omega, h2, .inl ⟨h1, .inl⟩⟩

/-- An instruction that goes on to the next one. -/
def linear : S.SInstr → Bool
  | .jmp _ | .jcc _ _ => false
  | _ => true

theorem linear_next {i : S.SInstr} (h : linear i = true) (a : Nat) : i.succsClosed a = [a + 1] := by
  cases i <;> first | rfl | cases h

theorem Road.flat (h : (c.all fun x => linear x.1) = true) (hl : l + c.length ≤ hi) (b : Bool) : Road c l hi b b := by
  refine .ahead (AllAt.of_get fun i x hx y hy => ?_) b
  rw [linear_next (List.all_eq_true.mp h x (List.mem_of_getElem? hx)), List.mem_singleton] at hy
  have := (List.getElem?_eq_some_iff.mp hx).1
  exact .inr ⟨by omega, by omega⟩

/-- A toll: behind it everything is behind one. -/
theorem Road.toll {x : S.SInstr × Option S.SOp} (h : linear x.1 = true) (ht : tolls x = true) (b : Bool) :
    Road [x] l (l + 1) b true := by
  refine ⟨fun a => b || decide (l < a), fun h => ?_, fun _ => ?_, fun i y hy => ?_⟩
  · simpa only [Nat.lt_irrefl, decide_false, Bool.or_false] using h
  · dsimp only
    rw [List.length_singleton, decide_eq_true (Nat.lt_succ_self l), Bool.or_true]
  · cases i with
    | succ i => cases hy
    | zero =>
      cases hy
      intro y hy
      rw [linear_next h, List.mem_singleton] at hy
      exact .inr ⟨by omega, by omega, .inl ⟨by omega, fun _ => .inr ht⟩⟩

/-- Straight code with a toll in it. -/
theorem Road.flatToll {x : S.SInstr × Option S.SOp} (h : ((c₁ ++ x :: c₂).all fun x => linear x.1) = true)
    (ht : tolls x = true) (b : Bool) : Road (c₁ ++ x :: c₂) l (l + (c₁ ++ x :: c₂).length) b true := by
  rw [List.all_append, List.all_cons] at h
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.2
  rw [List.length_append, List.length_cons]
  refine .append (.flat h1.1 (Nat.le_refl _) b) ?_ (by omega)
  exact .append (c₁ := [x]) (.toll h2.1 ht b) (.flat h2.2 (by rw [List.length_singleton]; omega) true)
    (by rw [List.length_singleton]; omega)

/-- What a test leads to: the next instruction, or `t`. -/
theorem test_edges {r t a : Nat} {i : Nat} {x : S.SInstr × Option S.SOp} (hx : (testI r t)[i]? = some x) (y : Nat)
    (hy : y ∈ x.1.succsClosed a) : y = a + 1 ∨ i = 2 ∧ y = t := by
  have hg : linear (getI .rax r) = true := by rw [getI]; split <;> rfl
  rcases i with _ | _ | _ | i
  · cases hx
    rw [linear_next hg, List.mem_singleton] at hy
    exact .inl hy
  · cases hx
    exact .inl (List.mem_singleton.mp hy)
  · cases hx
    rcases List.mem_cons.mp hy with h | h
    · exact .inr ⟨rfl, h⟩
    · exact .inl (List.mem_singleton.mp h)
  · cases hx

/-- An edge where the kinds of the addresses it leads to are told anew, no more of them behind a toll. -/
theorem Edge.less {T T' : Nat → Bool} {lo lo' hi' a : Nat} {x : S.SInstr × Option S.SOp} (h : Edge T lo hi a x)
    (h1 : lo' ≤ lo) (h2 : hi ≤ hi') (ha : T' a = T a) (hy : ∀ y, lo ≤ y → y ≤ hi → T' y = true → T y = true) :
    Edge T' lo' hi' a x := fun y h3 => by
  rcases h y h3 with h4 | ⟨h4, h5, h6⟩
  · exact .inl h4
  · refine .inr ⟨Nat.le_trans h1 h4, Nat.le_trans h5 h2, ?_⟩
    rw [ha]
    refine h6.imp (fun h => ⟨h.1, fun h' => h.2 (hy y h4 h5 h')⟩) fun h => ⟨h.1, ?_⟩
    exact Bool.eq_false_iff.mpr fun h' => Bool.false_ne_true (h.2.symm.trans (hy y h4 h5 h'))

/-- The edges of a test to addresses that are behind no toll the test is not. -/
theorem test_edge {W : Nat → Bool} {r t a lo hi i : Nat} {x : S.SInstr × Option S.SOp} (hx : (testI r t)[i]? = some x)
    (h1 : lo ≤ a) (h2 : a < t) (h3 : t ≤ hi) (h4 : W (a + 1) = true → W a = true)
    (h5 : i = 2 → W t = true → W a = true) : Edge W lo hi a x := fun y hy => by
  rcases test_edges hx y hy with rfl | ⟨h, rfl⟩
  · exact .inr ⟨by omega, by omega, .inl ⟨by omega, fun h => .inl (h4 h)⟩⟩
  · exact .inr ⟨by omega, h3, .inl ⟨h2, fun h' => .inl (h5 h h')⟩⟩

/-- A block behind a test that may leave it out. -/
theorem Road.cond {r : Nat} (h : Road c (l + 3) (l + 3 + c.length) b b₁) :
    Road (testI r (l + 3 + c.length) ++ c) l (l + 3 + c.length) b (b && b₁) := by
  obtain ⟨T, p1, p2, p3⟩ := h
  have hn : (testI r (l + 3 + c.length)).length = 3 := rfl
  obtain ⟨W, w1, w2, w3⟩ : ∃ W : Nat → Bool, (∀ a, a < l + 3 → W a = b) ∧
      (∀ a, l + 3 ≤ a → a < l + 3 + c.length → W a = T a) ∧ W (l + 3 + c.length) = (b && T (l + 3 + c.length)) :=
    ⟨fun a => if a < l + 3 then b else if a = l + 3 + c.length then b && T a else T a, fun a h => if_pos h,
      fun a h1 h2 => (if_neg (Nat.not_lt.mpr h1)).trans (if_neg (Nat.ne_of_lt h2)),
      (if_neg (by omega)).trans (if_pos rfl)⟩
  refine ⟨W, fun h => (w1 l (by omega)).symm.trans h, fun h => ?_, fun i x hx => ?_⟩
  · have h := Bool.and_eq_true_iff.mp h
    rw [List.length_append, hn, ← Nat.add_assoc, w3, h.1, p2 h.2]
    rfl
  · have ends : W (l + 3 + c.length) = true → b = true ∧ T (l + 3 + c.length) = true := fun h =>
      Bool.and_eq_true_iff.mp (w3.symm.trans h)
    by_cases hi' : i < 3
    · rw [List.getElem?_append_left (by omega)] at hx
      refine test_edge hx (by omega) (by omega) (Nat.le_refl _) (fun h => ?_) fun _ h => ?_ <;> rw [w1 _ (by omega)]
      · by_cases h1 : i = 2
        · subst h1
          by_cases h2 : c.length = 0
          · rw [show l + 2 + 1 = l + 3 + c.length by omega] at h
            exact (ends h).1
          · rw [w2 _ (by omega) (by omega)] at h
            exact p1 h
        · rwa [w1 _ (by omega)] at h
      · exact (ends h).1
    · rw [List.getElem?_append_right (by omega), hn] at hx
      have hl := (List.getElem?_eq_some_iff.mp hx).1
      have h1 := p3 _ x hx
      rw [show l + 3 + (i - 3) = l + i by omega] at h1
      refine h1.less (by omega) (Nat.le_refl _) (w2 _ (by omega) (by omega)) fun y g1 g2 h => ?_
      rcases Nat.lt_or_eq_of_le g2 with g2 | rfl
      · rwa [w2 y g1 g2] at h
      · exact (ends h).2

/-- Two blocks behind a test, of which it takes one. -/
theorem Road.alt {r : Nat} (h₁ : Road c₁ (l + 3) (l + 3 + c₁.length) b b₁)
    (h₂ : Road c₂ (l + 3 + c₁.length + 1) (l + 3 + c₁.length + 1 + c₂.length) b b₂) :
    Road (testI r (l + 3 + c₁.length + 1) ++ c₁ ++ plain [.jmp (l + 3 + c₁.length + 1 + c₂.length)] ++ c₂) l
      (l + 3 + c₁.length + 1 + c₂.length) b (b₁ && b₂) := by
  obtain ⟨T, p1, p2, p3⟩ := h₁
  obtain ⟨V, q1, q2, q3⟩ := h₂
  have hn : ∀ t, (testI r t).length = 3 := fun _ => rfl
  have hp : ∀ t, (plain [.jmp t]).length = 1 := fun _ => rfl
  obtain ⟨W, w1, w2, w3, w4⟩ : ∃ W : Nat → Bool, (∀ a, a < l + 3 → W a = b) ∧
      (∀ a, l + 3 ≤ a → a < l + 3 + c₁.length + 1 → W a = T a) ∧
      (∀ a, l + 3 + c₁.length + 1 ≤ a → a < l + 3 + c₁.length + 1 + c₂.length → W a = V a) ∧
      W (l + 3 + c₁.length + 1 + c₂.length) = (T (l + 3 + c₁.length) && V (l + 3 + c₁.length + 1 + c₂.length)) :=
    ⟨fun a => if a < l + 3 then b else if a < l + 3 + c₁.length + 1 then T a else
        if a = l + 3 + c₁.length + 1 + c₂.length then T (l + 3 + c₁.length) && V a else V a, fun a h => if_pos h,
      fun a h1 h2 => (if_neg (Nat.not_lt.mpr h1)).trans (if_pos h2),
      fun a h1 h2 => (if_neg (by omega)).trans ((if_neg (by omega)).trans (if_neg (Nat.ne_of_lt h2))),
      (if_neg (by omega)).trans ((if_neg (by omega)).trans (if_pos rfl))⟩
  have ends := fun h => Bool.and_eq_true_iff.mp (w4.symm.trans h)
  refine ⟨W, fun h => (w1 l (by omega)).symm.trans h, fun h => ?_, fun i x hx => ?_⟩
  · have h := Bool.and_eq_true_iff.mp h
    rw [List.length_append, List.length_append, List.length_append, hn, hp,
      show l + (3 + c₁.length + 1 + c₂.length) = l + 3 + c₁.length + 1 + c₂.length by omega, w4, p2 h.1, q2 h.2]
    rfl
  have second : ∀ y, l + 3 + c₁.length + 1 ≤ y → y ≤ l + 3 + c₁.length + 1 + c₂.length → W y = true → V y = true :=
    fun y g1 g2 h => by
      rcases Nat.lt_or_eq_of_le g2 with g2 | rfl
      · rwa [w3 y g1 g2] at h
      · exact (ends h).2
  by_cases hi1 : i < 3
  · rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (by rw [hn]; exact hi1)] at hx
    refine test_edge hx (by omega) (by omega) (by omega) (fun h => ?_) fun _ h => ?_ <;> rw [w1 _ (by omega)]
    · by_cases h1 : i = 2
      · subst h1
        rw [w2 _ (by omega) (by omega)] at h
        exact p1 h
      · rwa [w1 _ (by omega)] at h
    · exact q1 (second _ (Nat.le_refl _) (by omega) h)
  by_cases hi2 : i < 3 + c₁.length
  · rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by rw [hn]; omega), hn,
      List.getElem?_append_left (by omega)] at hx
    have h1 := p3 _ x hx
    rw [show l + 3 + (i - 3) = l + i by omega] at h1
    exact h1.less (by omega) (by omega) (w2 _ (by omega) (by omega)) fun y g1 g2 h => by
      rwa [w2 y g1 (by omega)] at h
  by_cases hi3 : i = 3 + c₁.length
  · subst hi3
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by rw [hn]; omega), hn,
      List.getElem?_append_right (by omega), show 3 + c₁.length - 3 - c₁.length = 0 by omega] at hx
    cases hx
    intro y hy
    obtain rfl := List.mem_singleton.mp hy
    refine .inr ⟨by omega, by omega, .inl ⟨by omega, fun h => .inl ?_⟩⟩
    rw [w2 _ (by omega) (by omega), ← Nat.add_assoc]
    exact (ends h).1
  · rw [List.getElem?_append_right (by rw [List.length_append, List.length_append, hn, hp]; omega), List.length_append,
      List.length_append, hn, hp] at hx
    have hl := (List.getElem?_eq_some_iff.mp hx).1
    have h1 := q3 _ x hx
    rw [show l + 3 + c₁.length + 1 + (i - (3 + c₁.length + 1)) = l + i by omega] at h1
    exact h1.less (by omega) (Nat.le_refl _) (w3 _ (by omega) (by omega)) second

/-- A loop whose block passes a toll on every way. -/
theorem Road.loop {r : Nat} (h : Road c (l + 3) (l + 3 + c.length) false true) (b : Bool) :
    Road (testI r (l + 3 + c.length + 1) ++ c ++ plain [.jmp l]) l (l + 3 + c.length + 1) b false := by
  obtain ⟨T, p1, p2, p3⟩ := h
  have hn : ∀ t, (testI r t).length = 3 := fun _ => rfl
  obtain ⟨W, w1, w2, w3⟩ : ∃ W : Nat → Bool, (∀ a, a < l + 3 → W a = false) ∧
      (∀ a, l + 3 ≤ a → a < l + 3 + c.length + 1 → W a = T a) ∧ W (l + 3 + c.length + 1) = false :=
    ⟨fun a => if a < l + 3 then false else if a < l + 3 + c.length + 1 then T a else false, fun a h => if_pos h,
      fun a h1 h2 => (if_neg (Nat.not_lt.mpr h1)).trans (if_pos h2),
      (if_neg (by omega)).trans (if_neg (Nat.lt_irrefl _))⟩
  refine ⟨W, fun h => (by rw [w1 l (by omega)] at h; cases h), fun h => (nomatch h), fun i x hx => ?_⟩
  by_cases hi1 : i < 3
  · rw [List.append_assoc, List.getElem?_append_left (by rw [hn]; exact hi1)] at hx
    refine test_edge hx (by omega) (by omega) (Nat.le_refl _) (fun h => ?_) fun _ h => ?_
    · by_cases h1 : i = 2
      · subst h1
        rw [w2 _ (by omega) (by omega)] at h
        cases p1 h
      · rw [w1 _ (by omega)] at h
        cases h
    · rw [w3] at h
      cases h
  by_cases hi2 : i < 3 + c.length
  · rw [List.append_assoc, List.getElem?_append_right (by rw [hn]; omega), hn,
      List.getElem?_append_left (by omega)] at hx
    have h1 := p3 _ x hx
    rw [show l + 3 + (i - 3) = l + i by omega] at h1
    exact h1.less (by omega) (by omega) (w2 _ (by omega) (by omega)) fun y g1 g2 h => by
      rwa [w2 y g1 (by omega)] at h
  · have hl := (List.getElem?_eq_some_iff.mp hx).1
    rw [List.length_append, List.length_append, hn, show (plain [.jmp l]).length = 1 from rfl] at hl
    obtain rfl : i = 3 + c.length := by omega
    rw [List.append_assoc, List.getElem?_append_right (by rw [hn]; omega), hn,
      List.getElem?_append_right (by omega), show 3 + c.length - 3 - c.length = 0 by omega] at hx
    cases hx
    intro y hy
    obtain rfl := List.mem_singleton.mp hy
    refine .inr ⟨Nat.le_refl _, by omega, .inr ⟨?_, w1 _ (by omega)⟩⟩
    rw [w2 _ (by omega) (by omega), ← Nat.add_assoc]
    exact p2 rfl

end Gabbro.Core.Lang.M0a
