module

public import Core.Lang.M0a.Proofs.Place.Names

/-
  Every instruction of a tree that ends with `stop` goes on to an instruction of the tree.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- `P` holds of each element of the list and its address, the first at `a`. -/
def AllAt {α : Type} (P : Nat → α → Prop) : Nat → List α → Prop
  | _, [] => True
  | a, x :: l => P a x ∧ AllAt P (a + 1) l

theorem AllAt.append {α : Type} {P : Nat → α → Prop} : ∀ {l m : List α} {a : Nat},
    AllAt P a (l ++ m) ↔ AllAt P a l ∧ AllAt P (a + l.length) m
  | [], m, a => by rw [List.nil_append, List.length_nil, Nat.add_zero, AllAt, true_and]
  | x :: l, m, a => by
    rw [List.cons_append, AllAt, AllAt, AllAt.append, and_assoc, List.length_cons,
      show a + 1 + l.length = a + (l.length + 1) by omega]

theorem AllAt.get {α : Type} {P : Nat → α → Prop} : ∀ {l : List α} {a : Nat}, AllAt P a l →
    ∀ i x, l[i]? = some x → P (a + i) x
  | [], _, _, i, x, h => by rw [List.getElem?_nil] at h; cases h
  | y :: l, a, h, 0, x, hx => by rw [List.getElem?_cons_zero] at hx; cases hx; exact h.1
  | y :: l, a, h, i + 1, x, hx => by
    rw [List.getElem?_cons_succ] at hx
    rw [show a + (i + 1) = a + 1 + i by omega]
    exact h.2.get i x hx

theorem AllAt.of_get {α : Type} {P : Nat → α → Prop} : ∀ {l : List α} {a : Nat},
    (∀ i x, l[i]? = some x → P (a + i) x) → AllAt P a l
  | [], _, _ => trivial
  | y :: l, a, h => ⟨h 0 y rfl, AllAt.of_get fun i x hx => by
      have := h (i + 1) x (by rw [List.getElem?_cons_succ]; exact hx)
      rwa [show a + (i + 1) = a + 1 + i by omega] at this⟩

theorem AllAt.mono {α : Type} {P Q : Nat → α → Prop} {l : List α} {a : Nat} (h : AllAt P a l)
    (hi : ∀ b x, P b x → Q b x) : AllAt Q a l := AllAt.of_get fun i x hx => hi _ _ (h.get i x hx)

theorem AllAt.map {α β : Type} {P : Nat → β → Prop} (f : α → β) : ∀ {l : List α} {a : Nat},
    AllAt P a (l.map f) ↔ AllAt (fun b x => P b (f x)) a l
  | [], _ => Iff.rfl
  | _ :: _, _ => and_congr Iff.rfl (AllAt.map f)

/-- The instruction at an address goes on inside `[lo, hi]`. -/
def Within (lo hi : Nat) (b : Nat) (x : Instr × Option Nat) : Prop := ∀ q ∈ x.1.succs b, lo ≤ q ∧ q ≤ hi

theorem Within.mono {lo hi lo' hi' b : Nat} {x : Instr × Option Nat} (h : Within lo hi b x) (h1 : lo' ≤ lo)
    (h2 : hi ≤ hi') : Within lo' hi' b x := fun q hq => ⟨h1.trans (h q hq).1, (h q hq).2.trans h2⟩

theorem AllAt.within {lo hi lo' hi' a : Nat} {l : List (Instr × Option Nat)} (h : AllAt (Within lo hi) a l)
    (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : AllAt (Within lo' hi') a l := h.mono fun _ _ h => h.mono h1 h2

theorem within_next {lo hi b : Nat} {x : Instr} {l : Option Nat} (hx : x.succs b = [b + 1]) (h1 : lo ≤ b + 1)
    (h2 : b + 1 ≤ hi) : Within lo hi b (x, l) := by
  intro q hq
  rw [hx] at hq
  rw [List.mem_singleton.mp hq]
  exact ⟨h1, h2⟩

theorem expr_within (ρ : Nat → Reg) (e : KExpr) : ∀ d t a,
    AllAt (Within a (a + e.size)) a ((e.instrs ρ d t).map (·, (none : Option Nat))) := by
  induction e with
  | lit n => exact fun d t a => ⟨within_next rfl (Nat.le_succ a) (Nat.le_refl _), trivial⟩
  | reg r => exact fun d t a => ⟨within_next rfl (Nat.le_succ a) (Nat.le_refl _), trivial⟩
  | bin o x y ihx ihy =>
    intro d t a
    rw [KExpr.instrs, List.map_append, List.map_append, AllAt.append, AllAt.append, List.length_append,
      List.length_map, List.length_map, length_instrs, length_instrs, KExpr.size]
    refine ⟨⟨(ihx _ _ a).within (Nat.le_refl _) (by omega), (ihy _ _ (a + x.size)).within (by omega) (by omega)⟩, ?_, ?_⟩
    · exact within_next rfl (by omega) (by omega)
    · exact trivial

theorem atom_within (ρ : Nat → Reg) (s : Atom) (a : Nat) (l : Option Nat) : Within a (a + 1) a (s.instr ρ, l) := by
  cases s with
  | stop => intro q hq; cases hq
  | more x _ => cases x <;> exact within_next rfl (Nat.le_succ a) (Nat.le_refl _)
  | _ => exact within_next rfl (Nat.le_succ a) (Nat.le_refl _)

theorem within_jump {lo hi b t : Nat} {l : Option Nat} (h1 : lo ≤ t) (h2 : t ≤ hi) : Within lo hi b (.jump t, l) := by
  intro q hq
  rw [List.mem_singleton.mp hq]
  exact ⟨h1, h2⟩

theorem within_branch {lo hi b t : Nat} {r : Reg} {l : Option Nat} (h1 : lo ≤ t) (h2 : t ≤ hi) (h3 : lo ≤ b + 1)
    (h4 : b + 1 ≤ hi) : Within lo hi b (.branch r t, l) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨h1, h2⟩
  · rw [List.mem_singleton.mp hq]
    exact ⟨h3, h4⟩

/-- The instructions of a tree go on inside it or right after it. -/
theorem code_within (ρ : Nat → Reg) (t : Reg) (k : KCode) : ∀ j a, AllAt (Within a (a + k.size)) a (k.instrs ρ t j a) := by
  induction k with
  | done => exact fun _ _ => trivial
  | set r e k ih =>
    intro j a
    rw [KCode.instrs, AllAt.append, List.length_map, length_instrs, KCode.size]
    exact ⟨(expr_within ρ e _ _ a).within (Nat.le_refl _) (by omega), (ih _ _).within (by omega) (by omega)⟩
  | atom s k ih =>
    intro j a
    rw [KCode.instrs, KCode.size]
    exact ⟨(atom_within ρ s a _).mono (Nat.le_refl _) (by omega), (ih _ _).within (by omega) (by omega)⟩
  | cond r x k ihx ihk =>
    intro j a
    rw [KCode.instrs, AllAt.append, List.length_cons, List.length_cons, length_instrs_code, KCode.size]
    refine ⟨⟨within_branch (by omega) (by omega) (by omega) (by omega), within_jump (by omega) (by omega),
      (ihx _ (a + 2)).within (by omega) (by omega)⟩, within_jump (by omega) (by omega), ?_⟩
    rw [show a + (x.size + 1 + 1) + 1 = a + x.size + 3 by omega]
    exact (ihk _ _).within (by omega) (by omega)
  | loop r x k ihx ihk =>
    intro j a
    rw [KCode.instrs, AllAt.append, List.length_cons, List.length_cons, length_instrs_code, KCode.size]
    refine ⟨⟨within_branch (by omega) (by omega) (by omega) (by omega), within_jump (by omega) (by omega),
      (ihx _ (a + 2)).within (by omega) (by omega)⟩, within_jump (by omega) (by omega), ?_⟩
    rw [show a + (x.size + 1 + 1) + 1 = a + x.size + 3 by omega]
    exact (ihk _ _).within (by omega) (by omega)
  | alt r x e k ihx ihe ihk =>
    intro j a
    rw [KCode.instrs, AllAt.append, AllAt.append, List.length_append, List.length_cons, List.length_cons,
      List.length_cons, length_instrs_code, length_instrs_code, KCode.size]
    refine ⟨⟨⟨within_branch (by omega) (by omega) (by omega) (by omega), within_jump (by omega) (by omega),
      (ihx _ (a + 2)).within (by omega) (by omega)⟩, within_jump (by omega) (by omega), ?_⟩,
      within_jump (by omega) (by omega), ?_⟩
    · rw [show a + (x.size + 1 + 1) + 1 = a + x.size + 3 by omega]
      exact (ihe _ _).within (by omega) (by omega)
    · rw [show a + (x.size + 1 + 1 + (e.size + 1)) + 1 = a + x.size + e.size + 4 by omega]
      exact (ihk _ _).within (by omega) (by omega)

theorem size_app (k m : KCode) : (k.app m).size = k.size + m.size := by
  induction k with
  | done => exact (Nat.zero_add _).symm
  | set r e k ih | atom s k ih | cond r x k _ ih | loop r x k _ ih | alt r x e k _ _ ih =>
    rw [KCode.app, KCode.size, KCode.size, ih]
    omega

theorem len_app (k m : KCode) : (k.app m).len = k.len + m.len := by
  induction k with
  | done => exact (Nat.zero_add _).symm
  | set r e k ih | atom s k ih | cond r x k _ ih | loop r x k _ ih | alt r x e k _ _ ih =>
    rw [KCode.app, KCode.len, KCode.len, ih]
    omega

theorem instrs_app (ρ : Nat → Reg) (t : Reg) (k m : KCode) : ∀ j a,
    (k.app m).instrs ρ t j a = k.instrs ρ t j a ++ m.instrs ρ t (j + k.len) (a + k.size) := by
  induction k with
  | done => exact fun _ _ => rfl
  | set r e k ih =>
    intro j a
    rw [KCode.app, KCode.instrs, KCode.instrs, ih, List.append_assoc, KCode.len, KCode.size,
      show j + 1 + k.len = j + (k.len + 1) by omega, show a + e.size + k.size = a + (e.size + k.size) by omega]
  | atom s k ih =>
    intro j a
    rw [KCode.app, KCode.instrs, KCode.instrs, ih, List.cons_append, KCode.len, KCode.size,
      show j + 1 + k.len = j + (k.len + 1) by omega, show a + 1 + k.size = a + (k.size + 1) by omega]
  | cond r x k _ ih | loop r x k _ ih =>
    intro j a
    rw [KCode.app, KCode.instrs, KCode.instrs, ih, KCode.len, KCode.size,
      show j + x.len + 2 + k.len = j + (x.len + k.len + 2) by omega,
      show a + x.size + 3 + k.size = a + (x.size + k.size + 3) by omega]
    simp only [List.append_assoc, List.cons_append]
  | alt r x e k _ _ ih =>
    intro j a
    rw [KCode.app, KCode.instrs, KCode.instrs, ih, KCode.len, KCode.size,
      show j + x.len + e.len + 3 + k.len = j + (x.len + e.len + k.len + 3) by omega,
      show a + x.size + e.size + 4 + k.size = a + (x.size + e.size + k.size + 4) by omega]
    simp only [List.append_assoc, List.cons_append]

/-- The code of a whole program: a tree and a last `stop`. -/
def KCode.whole (k : KCode) : KCode := k.app (.atom .stop .done)

theorem KCode.app_app (b c : KCode) : ∀ a : KCode, (a.app b).app c = a.app (b.app c)
  | .done => rfl
  | .set _ _ a | .atom _ a | .cond _ _ a | .loop _ _ a | .alt _ _ _ a => by
    rw [KCode.app, KCode.app, KCode.app_app b c a, KCode.app]

theorem lines_append (b : KCode) : ∀ a : KCode, (a.app b).lines = a.lines ++ b.lines
  | .done => rfl
  | .set _ _ a | .atom _ a | .cond _ _ a | .loop _ _ a | .alt _ _ _ a => by
    simp only [KCode.app, KCode.lines, lines_append b a, List.cons_append, List.append_assoc]

/-- With a last `stop` every instruction goes on to an instruction of the tree. -/
theorem whole_within (ρ : Nat → Reg) (t : Reg) (k : KCode) (j a : Nat) :
    AllAt (Within a (a + k.size)) a (k.whole.instrs ρ t j a) := by
  rw [KCode.whole, instrs_app, AllAt.append]
  exact ⟨code_within ρ t k j a, fun q hq => (by cases hq), trivial⟩

theorem size_whole (k : KCode) : k.whole.size = k.size + 1 := by
  rw [KCode.whole, size_app]
  rfl

end Gabbro.Core.Lang.M0a
