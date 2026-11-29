/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/TypSprungCode.lean
  Subject:   Static jump targets of straight-line expression code, by induction
             over the expression families. No definition, model statement or
             pinned statement is changed here.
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

theorem typSprungZiele_ne_nil (b : Befehl) (i : Nat) :
    typSprungZiele b i ≠ [] ↔ typIstZielbefehl b = true := by
  cases b <;> simp only [typSprungZiele, typIstZielbefehl, List.cons_ne_nil,
    Bool.false_eq_true, not_false_eq_true, not_true_eq_false, Bool.true_eq_false]

theorem typSprungIntern_leer : typSprungIntern Fragment.leer := by
  intro i b hmem
  simp only [Fragment.leer, List.getElem?_nil] at hmem

theorem typSprungIntern_einzel_nicht (b : Befehl) (h : typIstZielbefehl b = false) :
    typSprungIntern (Fragment.einzel b) := by
  intro i cmd hmem
  cases i with
  | zero =>
      simp only [Fragment.einzel, List.getElem?_cons_zero, Option.some.injEq] at hmem
      subst cmd
      have hnil : typSprungZiele b 0 = [] := by
        by_contra hne
        have ht : typIstZielbefehl b = true := (typSprungZiele_ne_nil b 0).mp hne
        rw [h] at ht
        cases ht
      refine ⟨?_, ?_⟩
      · intro ziel hz
        rw [hnil] at hz
        cases hz
      · cases b <;> simp only [typRueckDistanz, typIstZielbefehl] at h ⊢
  | succ i =>
      simp only [Fragment.einzel, List.getElem?_cons_succ, List.getElem?_nil] at hmem
      cases hmem

/-- A conditional expression jump followed by its right operand: both targets
    stay inside this piece of code, and the back edge is absent. -/
theorem typSprungIntern_logik {lhs rhs : Fragment} {src when d : Nat}
    (hlhs : typSprungIntern lhs) (hrhs : typSprungIntern rhs)
    (hd : d = rhs.code.length + 1) :
    typSprungIntern ((lhs.anhaengen (Fragment.einzel (Befehl.springeWenn src when d))).anhaengen rhs) := by
  intro i cmd hmem
  by_cases inLhs : i < lhs.code.length
  · have hmemL : lhs.code[i]? = some cmd := by
      simpa only [Fragment.anhaengen, List.getElem?_append_left inLhs] using hmem
    obtain ⟨hzBound, hback⟩ := hlhs i cmd hmemL
    refine ⟨?_, hback⟩
    intro ziel hz
    have bound := hzBound ziel hz
    simp only [Fragment.anhaengen, List.length_append, List.length_singleton]
    omega
  · have hgeL : lhs.code.length ≤ i := by omega
    by_cases atJump : i = lhs.code.length
    · subst i
      have htmp : (lhs.code ++ [Befehl.springeWenn src when d])[lhs.code.length]? = some cmd := by
        simpa only [Fragment.anhaengen, List.length_append, List.length_singleton,
          Nat.add_zero] using hmem
      have hmemJ : Befehl.springeWenn src when d = cmd := by
        simpa only [List.getElem?_append_right (Nat.le_refl _), List.getElem?_cons_zero,
          Option.some.injEq] using htmp
      subst cmd
      refine ⟨?_, ?_⟩
      · intro ziel hz
        simp only [typSprungZiele, List.mem_cons, List.mem_singleton, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl
        · simp only [Fragment.anhaengen, List.length_append, List.length_singleton]
          omega
        · simp only [Fragment.anhaengen, List.length_append, List.length_singleton]
          omega
      · simp only [typRueckDistanz]
    · have hgeJ : lhs.code.length + 1 ≤ i := by omega
      let j := i - (lhs.code.length + 1)
      have hiEq : i = lhs.code.length + 1 + j := by omega
      have hmemR : rhs.code[j]? = some cmd := by
        rw [hiEq] at hmem
        simpa only [j, Fragment.anhaengen, List.length_append, List.length_singleton,
          Nat.add_sub_cancel_left, List.getElem?_append_right hgeJ] using hmem
      obtain ⟨hzBound, hback⟩ := hrhs j cmd hmemR
      refine ⟨?_, hback⟩
      intro ziel hz
      have bound := hzBound ziel hz
      simp only [Fragment.anhaengen, List.length_append, List.length_singleton]
      omega

/-- Expression code has only one forward jump form, the short-circuit branch,
    whose target is the start of its right operand. -/
mutual

theorem typExprIntern (slot : Nat) (tree : Expr scope type) :
    typSprungIntern (expr slot tree) := by
  refine @Expr.rec scope
    (fun _ t => ∀ slot, typSprungIntern (expr slot t))
    (fun _ t => ∀ slot, typSprungIntern (itemCode slot t))
    (fun _ _ t => ∀ slot, typSprungIntern (labeledCode slot t))
    (fun _ t => ∀ slot, typSprungIntern (caseCode slot t))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    type tree slot
  all_goals
    intro slot
    simp only [expr, itemCode, labeledCode, caseCode, Fragment.einzel, Fragment.leer]
    first
    | exact typSprungIntern_leer
    | apply typSprungIntern_anhaengen
      · solve_by_elim
      · apply typSprungIntern_einzel_nicht
        simp only [typIstZielbefehl]
    | apply typSprungIntern_anhaengen
      · apply typSprungIntern_anhaengen
        · solve_by_elim
        · solve_by_elim
      · apply typSprungIntern_einzel_nicht
        simp only [typIstZielbefehl]
    | apply typSprungIntern_anhaengen
      · apply typSprungIntern_anhaengen
        · apply typSprungIntern_anhaengen
          · solve_by_elim
          · solve_by_elim
        · solve_by_elim
      · apply typSprungIntern_einzel_nicht
        simp only [typIstZielbefehl]
    | apply typSprungIntern_logik
      · solve_by_elim
      · solve_by_elim
      · rfl

theorem typItemIntern (slot : Nat) (tree : ExprItems scope types) :
    typSprungIntern (itemCode slot tree) := by
  cases tree with
  | empty => exact typSprungIntern_leer
  | next head tail =>
      simpa only [itemCode, Fragment.anhaengen] using
        typSprungIntern_anhaengen (typExprIntern slot head) (typItemIntern (slot + 1) tail)

theorem typLabeledIntern (slot : Nat) (tree : LabeledItems scope labels types) :
    typSprungIntern (labeledCode slot tree) := by
  cases tree with
  | empty => exact typSprungIntern_leer
  | next _ head tail =>
      simpa only [labeledCode, Fragment.anhaengen] using
        typSprungIntern_anhaengen (typExprIntern slot head) (typLabeledIntern (slot + 1) tail)

theorem typCaseIntern (slot : Nat) (tree : CasePayload scope payload) :
    typSprungIntern (caseCode slot tree) := by
  cases tree with
  | nullary => exact typSprungIntern_leer
  | value expression => exact typExprIntern slot expression

end

end Gabbro.Core.Ast.InternalState
