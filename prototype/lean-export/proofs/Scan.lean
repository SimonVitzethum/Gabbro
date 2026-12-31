import Source
import Words
/-!
# What a pass over all nodes finds

Three questions are asked of every node of a statement, wherever it lies: which variable it writes, which one it makes,
and whether it leaves. A pass goes from node to node, three words each time. Here is what it finds in each source tree.
-/
open Gab' Spec Source Prog

def isWrite (r : Int) : Bool := decide (r = source.SET ∨ r = source.TO ∨ r = source.LENT)
def isMake (r : Int) : Bool :=
  decide (r = source.LET ∨ r = source.BIND ∨ r = source.FOR ∨ r = source.EACH ∨ r = source.ELSE)
def isLeave (r : Int) : Bool := decide (r = source.RETURN ∨ r = source.FAIL ∨ r = source.BREAK ∨ r = source.CONTINUE ∨
  r = source.PASS ∨ r = source.ELSE ∨ r = source.RETURNED)

/-- The variable stands in the first child of the first child. -/
def writeOf (r : Int) (ws : List Int) : List Name := if isWrite r then [ws.getD 4 0] else []
def makeOf (r : Int) (ws : List Int) : List Name :=
  if isMake r then if ws.getD 0 0 = source.VARIABLE then [ws.getD 1 0] else [] else []

/-- What a pass finds that asks `f` of each node. -/
def pass {α : Type} (f : Int → List Int → List α) : List Int → List α
  | r :: _ :: _ :: ws => f r ws ++ pass f ws
  | _ => []

def leavesIn : List Int → Bool
  | r :: _ :: _ :: ws => isLeave r || leavesIn ws
  | _ => false

/-- Nodes of three words each, and what a question looks at is there. -/
def Neat : List Int → Prop
  | [] => True
  | r :: _ :: _ :: ws => (isWrite r = true → 6 ≤ ws.length) ∧ (isMake r = true → 3 ≤ ws.length) ∧ Neat ws
  | _ => False

/-- A pass over `ws` finds just this. -/
def Finds (ws : List Int) (writes makes : List Name) (leaves : Bool) : Prop := ∀ rest,
  (Neat rest → Neat (ws ++ rest)) ∧ pass writeOf (ws ++ rest) = writes ++ pass writeOf rest ∧
    pass makeOf (ws ++ rest) = makes ++ pass makeOf rest ∧ leavesIn (ws ++ rest) = (leaves || leavesIn rest)

theorem Finds.nil : Finds [] [] [] false := fun _ => ⟨id, rfl, rfl, rfl⟩

theorem Finds.append {a b : List Int} {w w' m m' : List Name} {l l' : Bool} (h : Finds a w m l) (g : Finds b w' m' l') :
    Finds (a ++ b) (w ++ w') (m ++ m') (l || l') := by
  intro rest
  obtain ⟨h1, h2, h3, h4⟩ := h (b ++ rest)
  obtain ⟨g1, g2, g3, g4⟩ := g rest
  rw [List.append_assoc]
  exact ⟨fun h => h1 (g1 h), by rw [h2, g2, List.append_assoc], by rw [h3, g3, List.append_assoc],
    by rw [h4, g4, Bool.or_assoc]⟩

theorem Finds.node {r v : Int} {ks : List Tree} {w w' m m' : List Name} {l : Bool}
    (n1 : isWrite r = true → 6 ≤ (forest ks).length) (n2 : isMake r = true → 3 ≤ (forest ks).length)
    (hw : ∀ rest, writeOf r (forest ks ++ rest) = w) (hm : ∀ rest, makeOf r (forest ks ++ rest) = m)
    (h : Finds (forest ks) w' m' l) : Finds (Tree.node r v ks).words (w ++ w') (m ++ m') (isLeave r || l) := by
  intro rest
  obtain ⟨h1, h2, h3, h4⟩ := h rest
  unfold Tree.words
  refine ⟨fun hr => ⟨fun h => ?_, fun h => ?_, h1 hr⟩, ?_, ?_, ?_⟩
  · have := n1 h; show 6 ≤ (forest ks ++ rest).length; rw [List.length_append]; omega
  · have := n2 h; show 3 ≤ (forest ks ++ rest).length; rw [List.length_append]; omega
  · show writeOf r (forest ks ++ rest) ++ pass writeOf (forest ks ++ rest) = _
    rw [hw, h2, List.append_assoc]
  · show makeOf r (forest ks ++ rest) ++ pass makeOf (forest ks ++ rest) = _
    rw [hm, h3, List.append_assoc]
  · show (isLeave r || leavesIn (forest ks ++ rest)) = _
    rw [h4, Bool.or_assoc]

/-- A row that no question is about, or only the last. -/
def calm (r : Int) : Bool := !isWrite r && !isMake r

theorem Finds.calm {r v : Int} {ks : List Tree} {w m : List Name} {l : Bool} (hr : calm r = true)
    (h : Finds (forest ks) w m l) : Finds (Tree.node r v ks).words w m (isLeave r || l) := by
  unfold _root_.calm at hr
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at hr
  obtain ⟨h1, h2⟩ := hr
  exact Finds.node (w := []) (m := []) (fun h => by rw [h1] at h; cases h) (fun h => by rw [h2] at h; cases h)
    (fun _ => by unfold writeOf; rw [h1]; rfl) (fun _ => by unfold makeOf; rw [h2]; rfl) h

theorem Finds.cons {t : Tree} {ts : List Tree} {w w' m m' : List Name} {l l' : Bool} (h : Finds t.words w m l)
    (g : Finds (forest ts) w' m' l') : Finds (forest (t :: ts)) (w ++ w') (m ++ m') (l || l') := h.append g

theorem Finds.last {t : Tree} {w m : List Name} {l : Bool} (h : Finds t.words w m l) : Finds (forest [t]) w m l := by
  rw [forest_one]; exact h

/-- Nothing is found in it. -/
abbrev Still (t : Tree) : Prop := Finds t.words [] [] false
abbrev StillAll (ts : List Tree) : Prop := Finds (forest ts) [] [] false

theorem StillAll.cons {t : Tree} {ts : List Tree} (h : Still t) (g : StillAll ts) : StillAll (t :: ts) := Finds.cons h g

def still (r : Int) : Bool := calm r && !isLeave r

theorem Still.node {r v : Int} {ks : List Tree} (hr : still r = true) (h : StillAll ks) : Still (.node r v ks) := by
  unfold still at hr
  rw [Bool.and_eq_true, Bool.not_eq_true'] at hr
  have := Finds.calm (v := v) hr.1 h
  rwa [hr.2] at this

theorem Still.leaf {r v : Int} (hr : still r = true) : Still (Source.leaf r v) := Still.node hr .nil

theorem StillAll.map {β : Type} {f : β → Tree} (xs : List β) (h : ∀ x, Still (f x)) : StillAll (xs.map f) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (h x) ih

theorem sign_still (s : Fin 18) : still (source.PLUS + s.val) = true := by revert s; decide

mutual
theorem expr_still : (e : Expr) → Still e.tree
  | .of ps => by unfold Expr.tree; exact .node rfl (parts_still ps)
theorem parts_still : (ps : List Part) → StillAll (partTrees ps)
  | [] => .nil
  | p :: ps => .cons (part_still p) (parts_still ps)
theorem exprs_still : (es : List Expr) → StillAll (exprTrees es)
  | [] => .nil
  | e :: es => .cons (expr_still e) (exprs_still es)
theorem part_still : (p : Part) → Still p.tree
  | .sign s => by unfold Part.tree; exact .leaf (sign_still s)
  | .number t | .code t | .yes | .no => by unfold Part.tree; exact .leaf rfl
  | .not p => by unfold Part.tree; exact .node rfl (.cons (part_still p) .nil)
  | .group e => by unfold Part.tree; exact .node rfl (.cons (expr_still e) .nil)
  | .array xs => by unfold Part.tree; exact .node rfl (exprs_still xs)
  | .repeated x n => by unfold Part.tree; exact .node rfl (.cons (expr_still x) (.cons (expr_still n) .nil))
  | .bytes cs => by unfold Part.tree; exact .node rfl (.map cs fun _ => .leaf rfl)
  | .case c xs => by unfold Part.tree; exact .node rfl (exprs_still xs)
  | .place p => by unfold Part.tree; exact place_still p
  | .call f xs => by unfold Part.tree; exact .node rfl (exprs_still xs)
  | .made r fs => by unfold Part.tree; exact .node rfl (fields_still fs)
theorem place_still : (p : Place) → Still p.tree
  | .of g x ss => by unfold Place.tree; exact .node rfl (.cons (.leaf (by cases g <;> rfl)) (steps_still ss))
theorem steps_still : (ss : List Step) → StillAll (stepTrees ss)
  | [] => .nil
  | s :: ss => .cons (step_still s) (steps_still ss)
theorem step_still : (s : Step) → Still s.tree
  | .field f => by unfold Step.tree; exact .leaf rfl
  | .index e => by unfold Step.tree; exact .node rfl (.cons (expr_still e) .nil)
  | .range a b => by unfold Step.tree; exact .node rfl (.cons (expr_still a) (.cons (expr_still b) .nil))
theorem fields_still : (fs : List Field) → StillAll (fieldTrees fs)
  | [] => .nil
  | .of f e :: fs => by unfold fieldTrees; exact .cons (.node rfl (.cons (expr_still e) .nil)) (fields_still fs)
end

theorem type_still : (t : Ty) → Still t.tree
  | .integer | .bool | .unit | .named _ => .leaf rfl
  | .list t => .node rfl (.cons (type_still t) .nil)

theorem spot_words (p : Spot) : ∃ ws, p.tree.words = source.PLACE :: 0 :: (3 + (forest (stepTrees (p.ways.map Way.step))).len) ::
    source.VARIABLE :: p.name :: 0 :: ws := by
  refine ⟨forest (stepTrees (p.ways.map Way.step)), ?_⟩
  unfold Spot.tree Spot.place Place.tree Tree.words
  rw [forest_cons, len_append]; rfl

/-- A node that writes the variable of its first child. -/
theorem Finds.write {r v : Int} {p : Spot} {ks : List Tree} (hr : (isWrite r && !isMake r && !isLeave r) = true)
    (h : StillAll ks) : Finds (Tree.node r v (p.tree :: ks)).words [p.name] [] false := by
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at hr
  obtain ⟨⟨h1, h2⟩, h3⟩ := hr
  obtain ⟨ws, hw⟩ := spot_words p
  have := Finds.node (r := r) (v := v) (w := [p.name]) (m := []) (ks := p.tree :: ks)
    (fun _ => by rw [forest_cons, hw]; simp only [List.cons_append, List.length_cons]; omega)
    (fun h => by rw [h2] at h; cases h)
    (fun _ => by unfold writeOf; rw [h1, forest_cons, hw]; rfl) (fun _ => by unfold makeOf; rw [h2]; rfl)
    (.cons (place_still p.place) h)
  rwa [h3] at this

theorem binder_words (x : Option Name) : ∃ r v, (Source.binder x).words = [r, v, 0] ∧
    (if r = source.VARIABLE then [v] else []) = x.toList := by
  cases x with
  | none => exact ⟨_, _, rfl, rfl⟩
  | some x => exact ⟨_, _, rfl, rfl⟩

theorem binder_still (x : Option Name) : Still (Source.binder x) := by cases x <;> exact .leaf rfl

/-- A node that makes the variable of its first child. -/
theorem Finds.make {r v : Int} {x : Option Name} {ks : List Tree} {w m : List Name} {l : Bool}
    (hr : (!isWrite r && isMake r) = true) (h : Finds (forest ks) w m l) :
    Finds (Tree.node r v (Source.binder x :: ks)).words w (x.toList ++ m) (isLeave r || l) := by
  rw [Bool.and_eq_true, Bool.not_eq_true'] at hr
  obtain ⟨h1, h2⟩ := hr
  obtain ⟨r', v', hw, hx⟩ := binder_words x
  exact Finds.node (r := r) (v := v) (w := []) (ks := Source.binder x :: ks)
    (fun h => by rw [h1] at h; cases h)
    (fun _ => by rw [forest_cons, hw]; simp only [List.cons_append, List.length_cons]; omega)
    (fun _ => by unfold writeOf; rw [h1]; rfl)
    (fun _ => by unfold makeOf; rw [h2, forest_cons, hw]; exact hx)
    (Finds.cons (binder_still x) h)

theorem args_find (xs : List Arg) : Finds (forest (xs.map Arg.tree)) (xs.flatMap Arg.writes) [] false := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases x with
    | value e => exact Finds.cons (expr_still e) ih
    | lent p => exact Finds.cons (Finds.write (r := source.LENT) (ks := []) rfl .nil) ih

def Source.Target.isReturned : Target → Bool
  | .returned => true
  | _ => false

theorem target_finds (t : Target) : Finds t.tree.words t.writes t.makes t.isReturned := by
  cases t with
  | nobody => exact Still.leaf rfl
  | bind x =>
    have := Finds.make (r := source.BIND) (v := 0) (x := x) (ks := []) rfl .nil
    rwa [List.append_nil] at this
  | to p => exact Finds.write (r := source.TO) (ks := []) rfl .nil
  | returned => exact Finds.calm (r := source.RETURNED) (ks := []) rfl .nil

theorem still_option {β : Type} (f : β → Tree) (h : ∀ x, Still (f x)) (o : Option β) : StillAll (o.map f).toList := by
  cases o with
  | none => exact .nil
  | some x => exact .cons (h x) .nil

mutual
theorem stmt_finds : (s : Stmt) → Finds s.tree.words s.writes s.makes s.leaves
  | .bind x e t => by
    unfold Stmt.tree Stmt.writes Stmt.makes Stmt.leaves
    have := Finds.make (r := source.LET) (v := 0) (x := x) rfl (StillAll.cons (expr_still e) (still_option _ type_still t))
    rwa [List.append_nil] at this
  | .set p e => by
    unfold Stmt.tree Stmt.writes Stmt.makes Stmt.leaves
    exact Finds.write rfl (.cons (expr_still e) .nil)
  | .effect t f xs h => by
    unfold Stmt.tree Stmt.writes Stmt.makes
    have h1 := target_finds t
    have h2 := Finds.calm (r := source.CALL) (v := f) rfl (args_find xs)
    have h3 := Finds.calm (r := source.DO) (v := 0) rfl (h1.cons (h2.cons (handler_finds h).last))
    simp only [List.append_nil, List.nil_append, ← List.append_assoc] at h3
    cases t <;> unfold Stmt.leaves <;> exact h3
  | .ret e => by
    unfold Stmt.tree Stmt.writes Stmt.makes Stmt.leaves
    exact Finds.calm rfl (still_option _ expr_still e)
  | .fail e => by
    unfold Stmt.tree Stmt.writes Stmt.makes Stmt.leaves
    exact Finds.calm rfl (.cons (expr_still e) .nil)
  | .stop | .again => by
    unfold Stmt.tree Stmt.writes Stmt.makes Stmt.leaves
    exact Finds.calm (ks := []) rfl .nil
  | .when c a => by
    unfold Stmt.tree Stmt.writes Stmt.makes Stmt.leaves
    have := Finds.calm (r := source.IF) (v := 0) rfl (Finds.cons (expr_still c) (block_finds a).last)
    simp only [List.append_nil, List.nil_append, Bool.or_false] at this; exact this
  | .choose c a b => by
    unfold Stmt.tree Stmt.writes Stmt.makes Stmt.leaves
    have := Finds.calm (r := source.IF) (v := 0) rfl
      (Finds.cons (expr_still c) ((block_finds a).cons (block_finds b).last))
    simp only [List.append_nil, List.nil_append, Bool.or_false] at this; exact this
  | .while c m b => by
    unfold Stmt.tree Stmt.writes Stmt.makes Stmt.leaves
    have := Finds.calm (r := source.WHILE) (v := 0) rfl
      (Finds.cons (expr_still c) (Finds.cons (expr_still m) (block_finds b).last))
    simp only [List.append_nil, List.nil_append, Bool.or_false] at this; exact this
  | .for x a z b => by
    unfold Stmt.tree Stmt.writes Stmt.makes Stmt.leaves
    have := Finds.make (r := source.FOR) (v := 0) (x := x) rfl
      (Finds.cons (expr_still a) (Finds.cons (expr_still z) (block_finds b).last))
    simp only [List.append_nil, List.nil_append, Bool.or_false] at this; exact this
  | .each x xs b => by
    unfold Stmt.tree Stmt.writes Stmt.makes Stmt.leaves
    have := Finds.make (r := source.EACH) (v := 0) (x := x) rfl (Finds.cons (expr_still xs) (block_finds b).last)
    simp only [List.append_nil, List.nil_append, Bool.or_false] at this; exact this
theorem handler_finds : (h : Handler) → Finds h.tree.words h.writes h.makes h.leaves
  | .none => by unfold Handler.tree; exact Still.leaf rfl
  | .pass => by unfold Handler.tree; exact Finds.calm (ks := []) rfl .nil
  | .other x b => by
    unfold Handler.tree Handler.writes Handler.makes Handler.leaves
    have := Finds.make (r := source.ELSE) (v := 0) (x := x) rfl (block_finds b).last
    exact this
theorem block_finds : (b : Block) → Finds b.tree.words b.writes b.makes b.leaves
  | .of ss => by unfold Block.tree Block.writes Block.makes Block.leaves; exact Finds.calm rfl (stmts_find ss)
theorem stmts_find : (ss : List Stmt) → Finds (forest (stmtTrees ss)) (allWrites ss) (allMakes ss) (anyLeaves ss)
  | [] => .nil
  | s :: ss => by unfold stmtTrees allWrites allMakes anyLeaves; exact (stmt_finds s).cons (stmts_find ss)
end
