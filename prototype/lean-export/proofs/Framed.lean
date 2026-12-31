import Runs
/-! # The value of an expression hangs only on the variables that it names -/
open Spec Prog Source Means Runs

namespace Same

theorem variables_kids {r v : Int} {ks : List Tree} {x : Name} (h : x ∈ variablesOf ks) : x ∈ variablesOf [.node r v ks] := by
  unfold variablesOf at h ⊢
  rw [show nodesOf [.node r v ks] = .node r v ks :: nodesOf ks from List.append_nil _, List.filterMap_cons]
  split
  · exact h
  · exact List.mem_cons_of_mem _ h
theorem variables_head {t : Tree} {ts : List Tree} {x : Name} (h : x ∈ variablesOf [t]) : x ∈ variablesOf (t :: ts) := by
  unfold variablesOf at h ⊢
  unfold nodesOf at h ⊢; unfold nodesOf at h
  rw [List.append_nil] at h
  rw [List.filterMap_append]; exact List.mem_append_left _ h
theorem variables_tail {t : Tree} {ts : List Tree} {x : Name} (h : x ∈ variablesOf ts) : x ∈ variablesOf (t :: ts) := by
  unfold variablesOf at h ⊢
  rw [show nodesOf (t :: ts) = nodes t ++ nodesOf ts by rw [nodesOf]]
  rw [List.filterMap_append]; exact List.mem_append_right _ h

section
variable {K V : Type} [DecidableEq K] (I : Sem K V) (key : Int → K) (D : desk.Desk) {σ τ : Means.Store K V}

/-- Both stores know the same of the variables in `ts`. -/
def On (key : Int → K) (σ τ : Means.Store K V) (ts : List Tree) : Prop := ∀ x ∈ variablesOf ts, σ (key x) = τ (key x)

variable {key}
omit [DecidableEq K] in
theorem On.kids {r v : Int} {ks : List Tree} (h : On key σ τ [.node r v ks]) : On key σ τ ks := fun x hx => h x (variables_kids hx)
omit [DecidableEq K] in
theorem On.head {t : Tree} {ts : List Tree} (h : On key σ τ (t :: ts)) : On key σ τ [t] := fun x hx => h x (variables_head hx)
omit [DecidableEq K] in
theorem On.tail {t : Tree} {ts : List Tree} (h : On key σ τ (t :: ts)) : On key σ τ ts := fun x hx => h x (variables_tail hx)

mutual
theorem expr_on : ∀ e : Expr, On key σ τ [e.tree] → expr I key D σ e = expr I key D τ e
  | .of ps, h => by unfold Expr.tree at h; unfold expr; rw [parts_on ps h.kids]
theorem parts_on : ∀ ps : List Part, On key σ τ (partTrees ps) → parts I key D σ ps = parts I key D τ ps
  | [], _ => by unfold parts; rfl
  | p :: ps, h => by unfold partTrees at h; unfold parts; rw [part_on p h.head, parts_on ps h.tail]
theorem exprs_on : ∀ es : List Expr, On key σ τ (exprTrees es) → exprs I key D σ es = exprs I key D τ es
  | [], _ => by unfold exprs; rfl
  | e :: es, h => by unfold exprTrees at h; unfold exprs; rw [expr_on e h.head, exprs_on es h.tail]
theorem part_on : ∀ p : Part, On key σ τ [p.tree] → part I key D σ p = part I key D τ p
  | .sign _, _ | .number _, _ | .code _, _ | .yes, _ | .no, _ | .bytes _, _ => by unfold part; rfl
  | .not p, h => by unfold Part.tree at h; unfold part; rw [part_on p h.kids]
  | .group e, h => by unfold Part.tree at h; unfold part; rw [expr_on e h.kids]
  | .array xs, h => by unfold Part.tree at h; unfold part; rw [exprs_on xs h.kids]
  | .repeated x n, h => by unfold Part.tree at h; unfold part; rw [expr_on x h.kids.head, expr_on n h.kids.tail]
  | .case c xs, h => by unfold Part.tree at h; unfold part; rw [exprs_on xs h.kids]
  | .place p, h => by unfold Part.tree at h; unfold part; rw [place_on p h]
  | .call f xs, h => by unfold Part.tree at h; unfold part; rw [exprs_on xs h.kids]
  | .made r fs, h => by unfold Part.tree at h; unfold part; rw [fields_on fs h.kids]
theorem place_on : ∀ p : Place, On key σ τ [p.tree] → place I key D σ p = place I key D τ p
  | .of true x ss, h => by unfold Place.tree at h; unfold place; rw [steps_on ss _ h.kids.tail]
  | .of false x ss, h => by
    unfold Place.tree at h; unfold place
    rw [steps_on ss _ h.kids.tail, h.kids.head x (by unfold variablesOf nodesOf leaf nodes nodesOf; exact List.mem_cons_self)]
theorem steps_on : ∀ (ss : List Step) (v : V), On key σ τ (stepTrees ss) → steps I key D σ ss v = steps I key D τ ss v
  | [], _, _ => by unfold steps; rfl
  | s :: ss, v, h => by unfold stepTrees at h; unfold steps; rw [step_on s v h.head, steps_on ss _ h.tail]
theorem step_on : ∀ (s : Step) (v : V), On key σ τ [s.tree] → step I key D σ s v = step I key D τ s v
  | .field _, _, _ => by unfold step; rfl
  | .index e, v, h => by unfold Step.tree at h; unfold step; rw [expr_on e h.kids]
  | .range a b, v, h => by unfold Step.tree at h; unfold step; rw [expr_on a h.kids.head, expr_on b h.kids.tail]
theorem fields_on : ∀ fs : List Field, On key σ τ (fieldTrees fs) → fields I key D σ fs = fields I key D τ fs
  | [], _ => by unfold fields; rfl
  | .of f e :: fs, h => by unfold fieldTrees at h; unfold fields; rw [expr_on e h.head.kids, fields_on fs h.tail]
end

theorem ways_on : ∀ ws : List Way, On key σ τ (ws.map fun w => w.step.tree) → ws.map (way I key D σ) = ws.map (way I key D τ)
  | [], _ => rfl
  | .field f :: ws, h => by rw [List.map_cons, List.map_cons, ways_on ws h.tail]; rfl
  | .index e :: ws, h => by
    rw [List.map_cons, List.map_cons, ways_on ws h.tail]
    show Sum.inr (expr I key D σ e) :: _ = Sum.inr (expr I key D τ e) :: _
    rw [expr_on I D e (h.head : On key σ τ [Tree.node Prog.source.INDEX 0 [e.tree]]).kids]
end
end Same
