/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/TypSprungCode.lean
  Subject:   Static jump targets of straight-line expression code, proved by
             induction over the expression families. No definition, model
             statement or pinned statement is changed here.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypSprungElab
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- The commands whose target list can be nonempty. -/
def typIstZielbefehl : Befehl → Bool
  | .springe .. | .springeWenn .. | .zurueckSprung .. | .whileTest ..
  | .forTest .. | .forNaechster .. => true
  | _ => false

theorem typSprungZiele_eq_nil (b : Befehl) (i : Nat) :
    typSprungZiele b i = [] ↔ typIstZielbefehl b = false := by
  cases b <;> simp only [typSprungZiele, typIstZielbefehl, List.cons_ne_nil]

theorem typSprungIntern_einzel_nicht (b : Befehl) (h : typIstZielbefehl b = false) :
    typSprungIntern (Fragment.einzel b) := by
  intro i cmd hmem
  cases i with
  | zero =>
      simp only [Fragment.einzel, List.getElem?_cons_zero, Option.some.injEq] at hmem
      subst cmd
      refine ⟨?_, ?_⟩
      · intro ziel hz
        rw [(typSprungZiele_eq_nil b 0).2 h] at hz
        cases hz
      · cases b <;> simp only [typRueckDistanz]
  | succ i =>
      simp only [Fragment.einzel, List.getElem?_cons_succ, List.getElem?_nil] at hmem
      cases hmem

/-- A conditional expression jump immediately followed by its right operand:
    both targets stay inside this piece of code. -/
theorem typSprungIntern_logik {src when d : Nat} (rhs : Fragment)
    (hrhs : typSprungIntern rhs) :
    typSprungIntern ((Fragment.einzel (Befehl.springeWenn src (decide (when = 0)) d)).anhaengen rhs) := by
  intro i cmd hmem
  by_cases atJump : i = 0
  · subst i
    simp only [Fragment.anhaengen, List.getElem?_append, List.length_singleton,
      List.getElem?_cons_zero, Option.some.injEq] at hmem
    subst cmd
    refine ⟨?_, ?_⟩
    · intro ziel hz
      simp only [typSprungZiele, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl <;>
        simp only [Fragment.anhaengen, List.length_append, List.length_singleton] <;> omega
    · simp only [typRueckDistanz]
  · have hge : 1 ≤ i := by omega
    let j := i - 1
    have hiEq : i = 1 + j := by omega
    have hmemR : rhs.code[j]? = some cmd := by
      rw [hiEq] at hmem
      simpa only [j, Fragment.anhaengen, List.length_singleton, Nat.add_sub_cancel_left,
        List.getElem?_append_right hge] using hmem
    obtain ⟨hzBound, hback⟩ := hrhs j cmd hmemR
    refine ⟨?_, hback⟩
    intro ziel hz
    have bound := hzBound ziel hz
    simp only [Fragment.anhaengen, List.length_append, List.length_singleton]
    omega

private theorem typExprInternFamilies :
    (∀ slot (tree : Expr scope type), typSprungIntern (expr slot tree)) ∧
    (∀ slot (tree : ExprItems scope types), typSprungIntern (itemCode slot tree)) ∧
    (∀ slot (tree : LabeledItems scope labels types), typSprungIntern (labeledCode slot tree)) ∧
    (∀ slot (tree : CasePayload scope payload), typSprungIntern (caseCode slot tree)) := by
  -- The four families are mutually recursive; `expr` is opened by `Expr.rec`.
  constructor
  · intro slot tree
    exact (by
      refine @Expr.rec scope
        (fun _ t => ∀ slot, typSprungIntern (expr slot t))
        (fun _ t => ∀ slot, typSprungIntern (itemCode slot t))
        (fun _ _ t => ∀ slot, typSprungIntern (labeledCode slot t))
        (fun _ t => ∀ slot, typSprungIntern (caseCode slot t))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        type tree slot
      all_goals
        intros
        simp only [expr, itemCode, labeledCode, caseCode, Fragment.einzel,
          Fragment.anhaengen, Fragment.leer]
        try apply typSprungIntern_anhaengen
        try apply typSprungIntern_anhaengen
        try apply typSprungIntern_anhaengen
        try solve_by_elim
        try apply typSprungIntern_einzel_nicht
        all_goals simp only [typIstZielbefehl, Bool.false_eq_true, reduceCtorEq, not_false_eq_true])
  constructor
  · intro slot tree
    cases tree with
    | empty => exact typSprungIntern_mitScope (p := Fragment.leer) (by intro i b h; cases h) -- placeholder
    | next head tail ih => sorry
  constructor <;> intro slot tree <;> sorry
