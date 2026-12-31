import Group
import Node
import Prog.translate
/-! # The page of a declaration is the text of what `Lower` says -/
open Gab' Spec Source

/-- Every token begins at a place in the text. -/
def Placed (D : Desk) : Prop := ∀ k : Int, 0 ≤ D.t.start[k]!

def namesOf (D : Desk) : Names := names { start := D.t.start, stop := D.t.stop, bytes := D.t.bytes }

/-- The texts of these trees one behind the other. -/
def textOf (D : Desk) (ts : List Tree) : Option (List Int) :=
  match ts with
  | [] => some []
  | t :: ts => do some ((← t.text Prog.pattern.TEXTS (namesOf D) 0) ++ (← textOf D ts))

theorem textOf_append (D : Desk) (a b : List Tree) {x y : List Int} (h : textOf D a = some x) (g : textOf D b = some y) :
    textOf D (a ++ b) = some (x ++ y) := by
  induction a generalizing x with
  | nil => cases h; exact g
  | cons t a ih =>
    unfold textOf at h
    show textOf D (t :: (a ++ b)) = _
    unfold textOf
    cases h1 : t.text Prog.pattern.TEXTS (namesOf D) 0 with
    | none => rw [h1] at h; cases h
    | some u =>
      cases h2 : textOf D a with
      | none => rw [h1, h2] at h; cases h
      | some v =>
        rw [h1, h2] at h; cases h
        rw [ih h2]; show some (u ++ (v ++ y)) = _; rw [← List.append_assoc]

theorem slice {o : Wds} {i : Int} {ws : List Int} (hs : Good o) (h : At o.all i ws) : o.word[(i, i + ws.len)]! = ws := by
  have hl := h.len
  rw [hs.len] at hl
  obtain ⟨h0, h1, r, h2⟩ := h
  obtain ⟨a, b, c⟩ := hs
  show (o.word.take (i + ws.len).toNat).drop i.toNat = ws
  have h3 : (o.word.take (i + ws.len).toNat) = o.all.take (i + ws.len).toNat := by
    unfold Prog.tree.Words.all upto
    rw [List.take_take, Nat.min_eq_left (by omega)]
  rw [h3, List.drop_take, h2, show (i + ws.len).toNat - i.toNat = ws.length by simp only [List.len]; omega, List.take_left]

theorem At.grow {xs ws : List Int} {u i : Int} (h : At (upto xs u) i ws) : At xs i ws := by
  obtain ⟨h0, h1, r, h2⟩ := h
  have h3 : (upto xs u).length ≤ xs.length := by unfold upto; rw [List.length_take]; omega
  refine ⟨h0, by simp only [List.len] at *; omega, r ++ xs.drop u.toNat, ?_⟩
  have h4 : xs = upto xs u ++ xs.drop u.toNat := (List.take_append_drop _ _).symm
  conv => lhs; rw [h4]
  rw [List.drop_append_of_le_length (by simp only [List.len] at h1; omega), h2, List.append_assoc]

theorem lean_wrote (N : Prog.print.Names) (t : Tree) (p : List Int) (u : Int) (hN : ∀ k : Int, 0 ≤ N.start[k]!) (h0 : 0 ≤ u)
    (h1 : u ≤ p.len) : Wrote p u (fun s => t.text Prog.pattern.TEXTS (names N) 0 = some s) (Prog.print.lean N t.words p u) := by
  have hw := write_correct Prog.pattern.TEXTS N t p u hN h0 h1
  unfold Prog.print.lean
  refine body_of ?_
  tidy
  generalize Prog.print.write Prog.pattern.TEXTS N t.words p u = r at hw ⊢
  obtain ⟨r, q⟩ := r
  cases r with
  | error e => intro _ h; cases h
  | ok v => intro _ h; cases h; exact hw v rfl

/-- What the trees say stands behind the rest of the page. -/
theorem text_wrote (D : Desk) (hD : Placed D) {o : Wds} {ts : List Tree} (ho : Good o) (h : o.all = forest ts) (p : List Int)
    (u : Int) (h0 : 0 ≤ u) (h1 : u ≤ p.len) :
    Wrote p u (fun s => textOf D ts = some s) (Prog.translate.text D o p u) := by
  obtain ⟨h2, h3⟩ := used_all ho h
  have hw := fun (t : Tree) p u (h0 : 0 ≤ u) (h1 : u ≤ List.len p) =>
    lean_wrote { start := D.t.start, stop := D.t.stop, bytes := D.t.bytes } t p u hD h0 h1
  unfold Prog.translate.text
  obtain ⟨fw, hd⟩ : ∃ d, d = Prog.print.lean := ⟨_, rfl⟩
  rw [← hd] at hw ⊢
  clear hd
  refine body_of ?_
  tidy
  refine loop_wp (fun t => ∃ (a b : List Tree) (x : List Int), ts = a ++ b ∧ textOf D a = some x ∧ At o.all t.2.2 (forest b) ∧
    t.2.2 + (forest b).len = o.used ∧ t.2.1.len = p.len ∧ 0 ≤ t.1 ∧ t.1 ≤ p.len ∧ upto t.2.1 t.1 = upto p u ++ x)
    ⟨[], ts, [], rfl, rfl, h2, h3, rfl, h0, h1, (List.append_nil _).symm⟩ ?_ ?_
  · rintro ⟨v, q, i⟩ ⟨a, b, x, g1, g2, g3, g4, g5, g6, g7, g8⟩ hc
    have hi : i < o.used := of_decide_eq_true hc
    dsimp only at g3 g4 g5 g6 g7 g8
    cases b with
    | nil => have : (forest []).len = 0 := rfl; omega
    | cons t b =>
      rw [forest_cons] at g3 g4
      rw [len_append] at g4
      have h5 := words_pos t; have h6 := len_nonneg (forest b)
      tidy
      rw [after_tree g3.left.grow (by omega)]
      tidy
      rw [slice ho g3.left]
      have h7 := hw t q v g6 (by omega)
      generalize fw _ t.words q v = r at h7 ⊢
      obtain ⟨r, q'⟩ := r
      cases r with
      | error e => intro _ h; cases h
      | ok v' =>
        obtain ⟨k1, k2, k3, y, k4, k5⟩ := h7 v' rfl
        refine ⟨⟨a ++ [t], b, x ++ y, by rw [g1, List.append_assoc]; rfl, textOf_append D a [t] g2 ?_, g3.right,
          by dsimp only; omega, k1.trans g5, k2, by dsimp only at *; omega, ?_⟩, by dsimp only; omega⟩
        · unfold textOf namesOf; rw [k4]
          show some (y ++ []) = _; rw [List.append_nil]
        · dsimp only at k5 ⊢; rw [k5, g8, List.append_assoc]
  · rintro ⟨v, q, i⟩ ⟨a, b, x, g1, g2, g3, g4, g5, g6, g7, g8⟩ hc
    have hi : ¬ i < o.used := of_decide_eq_false hc
    dsimp only at g3 g4 g5 g6 g7 g8
    cases b with
    | cons t b => rw [forest_cons, len_append] at g4; have := words_pos t; have := len_nonneg (forest b); omega
    | nil =>
      rw [List.append_nil] at g1; subst g1
      intro _ h; cases h
      exact ⟨g5, g6, g7, x, g2, g8⟩

/-- From the source tree of a declaration to its page: what the program writes is the text of what `Lower` says. -/
theorem page_of (D : Desk) (hD : Placed D) {s o o' : Wds} (d : Decl) (hs : Good s) (ho : Good o) (h0 : o.used = 0)
    (h : s.all = d.tree.words) (hw : Prog.«lower».trees D s false o = (.ok (), o')) (p : List Int) (u : Int) (h1 : 0 ≤ u)
    (h2 : u ≤ p.len) : Wrote p u (fun t => textOf D [Lower.declaration D d] = some t) (Prog.translate.text D o' p u) := by
  have h3 := trees_adds D hs d h ho () (by rw [hw])
  rw [hw] at h3
  have h4 : o.all = [] := by unfold Prog.tree.Words.all; rw [h0]; rfl
  refine text_wrote D hD h3.1 ?_ p u h1 h2
  rw [h3.2, h4, List.nil_append, forest_one]

/-- The same for functions that call each other. -/
theorem page_of_group (D : Desk) (hD : Placed D) {s o o' : Wds} (f : Function) (fs : List Function) (hs : Good s) (ho : Good o)
    (h0 : o.used = 0) (h : s.all = forest ((f :: fs).map Function.tree))
    (hw : Prog.«lower».trees D s true o = (.ok (), o')) (p : List Int) (u : Int) (h1 : 0 ≤ u) (h2 : u ≤ p.len) :
    Wrote p u (fun t => textOf D (Lower.group D (f :: fs)) = some t) (Prog.translate.text D o' p u) := by
  have h3 := group_adds D hs f fs h ho () (by rw [hw])
  rw [hw] at h3
  have h4 : o.all = [] := by unfold Prog.tree.Words.all; rw [h0]; rfl
  refine text_wrote D hD h3.1 ?_ p u h1 h2
  rw [h3.2, h4, List.nil_append]

#print axioms page_of
#print axioms page_of_group
