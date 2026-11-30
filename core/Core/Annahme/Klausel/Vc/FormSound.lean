/-
  File:      core/Core/Annahme/Klausel/Vc/FormSound.lean
  Subject:   Soundness of the translation of Boolean expressions into clause formulas.

  Every Boolean construct the formula layer translates is covered: literals, locals, negation,
  the two Boolean connectives and all six comparisons. The term side of a comparison is carried
  by the proved integer term soundness theorem, in either snapshot.
-/
module

public import Core.Annahme.Klausel.Vc.TermSound
public import Core.Annahme.Klausel.Vc.Wp

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vc

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme.Klausel

/-- The shapes of Boolean expressions the formula layer translates. -/
inductive FormExprShape : {scope : Scope} → Expr scope .bool → Prop where
  | trueLit : FormExprShape (.trueLit)
  | falseLit : FormExprShape (.falseLit)
  | var (ref : Local scope .bool) (visible : ref.visible)
      (ordinary : ordinaryLocal ref.binding.name) : FormExprShape (.variable ref visible ordinary)
  | neg (operand : Expr scope .bool) (h : FormExprShape operand) :
      FormExprShape (.not operand)
  | compare (op : Compare) (left : Expr scope (.int a b)) (right : Expr scope (.int c d))
      (hl : IntTermShape left) (hr : IntTermShape right) :
      FormExprShape (.compare op left right)
  | logic (op : Logic) (left right : Expr scope .bool)
      (hl : FormExprShape left) (hr : FormExprShape right) :
      FormExprShape (.logic op left right)

/-- The shape family is inhabited. -/
theorem formExprShape_erfuellbar : ∃ (scope : Scope) (e : Expr scope .bool), FormExprShape e := by
  exact ⟨[], Expr.trueLit, FormExprShape.trueLit⟩

/-- The connective shape is inhabited, so its soundness case is not vacuous. -/
theorem formLogicShape_erfuellbar : ∃ (scope : Scope) (e : Expr scope .bool), FormExprShape e := by
  exact ⟨[], Expr.logic .and Expr.trueLit Expr.falseLit,
    FormExprShape.logic .and Expr.trueLit Expr.falseLit
      FormExprShape.trueLit FormExprShape.falseLit⟩

/-- The Boolean runtime sort is the clause Boolean; the equality is recorded so a proof can cross
    it without forcing `Wert` to unfold. -/
theorem wertBool_eq : Wert .bool = Bool := rfl

/-- The short-circuit step at a Boolean value is the corresponding connective. The condition keeps
    the named skip value, so the `ite` carries a Boolean decider and no type rewrite is needed. -/
theorem logicAndBool (a b : Bool) : (if a = Logic.and.skips then a else b) = (a && b) := by
  cases a <;> cases b <;> rfl

theorem logicOrBool (a b : Bool) : (if a = Logic.or.skips then a else b) = (a || b) := by
  cases a <;> cases b <;> rfl

/-- The conjunction agrees with the short-circuit runtime connective. -/
theorem logicAndValue {scope : Scope} (left right : Expr scope .bool) (ρ : Umgebung scope) :
    (Expr.logic .and left right).wert ρ = ((left.wert ρ) && (right.wert ρ)) := by
  simp only [Expr.wert]
  exact logicAndBool (left.wert ρ) (right.wert ρ)

/-- The disjunction agrees with the short-circuit runtime connective. -/
theorem logicOrValue {scope : Scope} (left right : Expr scope .bool) (ρ : Umgebung scope) :
    (Expr.logic .or left right).wert ρ = ((left.wert ρ) || (right.wert ρ)) := by
  simp only [Expr.wert]
  exact logicOrBool (left.wert ρ) (right.wert ρ)

/-- **Formula translation soundness**: the translated formula holds exactly when the source
    Boolean expression is true, in the assignment built from one runtime environment. -/
theorem formOfExprLayer_sound (old : Bool) {scope : Scope} {e : Expr scope .bool}
    (hs : FormExprShape e) (ρ : Umgebung scope) {f : Form}
    (h : formOfExprLayer old e = some f) :
    holdsBool (envOfUmgebung scope ρ) f = (e.wert ρ) := by
  cases hs with
  | trueLit =>
      simp only [formOfExprLayer] at h
      cases h
      rfl
  | falseLit =>
      simp only [formOfExprLayer] at h
      cases h
      rfl
  | var ref visible ordinary =>
      by_cases hold : old
      · simp only [formOfExprLayer, hold] at h
        cases h
      · simp only [formOfExprLayer, hold] at h
        cases h
        simp only [holdsBool, valEq, evalTerm, envOfUmgebung, envPair]
        rw [getAt_valsOfScope, valOfWert_bool]
        cases hb : (ρ ref) <;> simp only [hb, Expr.wert, valEq] <;> decide
  | neg operand ih =>
      cases hn : formOfExprLayer old operand with
      | none => simp only [formOfExprLayer, hn] at h; cases h
      | some f' =>
          simp only [formOfExprLayer, hn] at h
          cases h
          have heq := formOfExprLayer_sound old ih ρ hn
          rw [holdsBool, heq]
          simp only [Expr.wert, Bool.not_eq_true]
  | logic op left right hl hr =>
      cases op with
      | and =>
          cases hleft : formOfExprLayer old left with
          | none => simp only [formOfExprLayer, hleft] at h; cases h
          | some fl =>
            cases hright : formOfExprLayer old right with
            | none => simp only [formOfExprLayer, hleft, hright] at h; cases h
            | some fr =>
              simp only [formOfExprLayer, hleft, hright] at h
              cases h
              have h1 := formOfExprLayer_sound old hl ρ hleft
              have h2 := formOfExprLayer_sound old hr ρ hright
              rw [holdsBool, h1, h2]
              exact (logicAndValue left right ρ).symm
      | or =>
          cases hleft : formOfExprLayer old left with
          | none => simp only [formOfExprLayer, hleft] at h; cases h
          | some fl =>
            cases hright : formOfExprLayer old right with
            | none => simp only [formOfExprLayer, hleft, hright] at h; cases h
            | some fr =>
              simp only [formOfExprLayer, hleft, hright] at h
              cases h
              have h1 := formOfExprLayer_sound old hl ρ hleft
              have h2 := formOfExprLayer_sound old hr ρ hright
              rw [holdsBool, h1, h2]
              exact (logicOrValue left right ρ).symm
  | compare op left right hl hr =>
      cases hleft : termOfExprLayer old left with
      | none => simp only [formOfExprLayer, hleft] at h; cases h
      | some tl =>
        cases hright : termOfExprLayer old right with
        | none => simp only [formOfExprLayer, hleft, hright] at h; cases h
        | some tr =>
          have h1 := termOfExprLayer_int_sound old hl ρ hleft
          have h2 := termOfExprLayer_int_sound old hr ρ hright
          cases op with
          | eq =>
              simp only [formOfExprLayer, hleft, hright] at h
              cases h
              simp only [holdsBool, evalInt, valEq, h1, h2]
              simp only [valEq, Expr.wert, Compare.eval]
          | ne =>
              simp only [formOfExprLayer, hleft, hright] at h
              cases h
              simp only [holdsBool, evalInt, valEq, h1, h2]
              simp only [valEq, Expr.wert, Compare.eval]
              by_cases heq : (left.wert ρ).wert = (right.wert ρ).wert
              · have hne : ¬ ((left.wert ρ).wert ≠ (right.wert ρ).wert) := by
                  intro hbad
                  exact hbad heq
                have hEqTrue : Decidable.decide ((left.wert ρ).wert = (right.wert ρ).wert) = true :=
                  decide_eq_true_eq.mpr heq
                have hNeFalse : Decidable.decide ((left.wert ρ).wert ≠ (right.wert ρ).wert) = false :=
                  decide_eq_false_iff_not.mpr hne
                simp only [hEqTrue, hNeFalse, Bool.not_true]
              · have hne : (left.wert ρ).wert ≠ (right.wert ρ).wert := heq
                have hEqFalse : Decidable.decide ((left.wert ρ).wert = (right.wert ρ).wert) = false :=
                  decide_eq_false_iff_not.mpr hne
                have hNeTrue : Decidable.decide ((left.wert ρ).wert ≠ (right.wert ρ).wert) = true :=
                  decide_eq_true_eq.mpr hne
                simp only [hEqFalse, hNeTrue, Bool.not_false]
          | lt =>
              simp only [formOfExprLayer, hleft, hright] at h
              cases h
              simp only [holdsBool, evalInt, valEq, h1, h2]
              simp only [evalInt, valEq, Expr.wert, Compare.eval]
          | le =>
              simp only [formOfExprLayer, hleft, hright] at h
              cases h
              simp only [holdsBool, evalInt, valEq, h1, h2]
              simp only [evalInt, valEq, Expr.wert, Compare.eval]
          | gt =>
              simp only [formOfExprLayer, hleft, hright] at h
              cases h
              simp only [holdsBool, evalInt, valEq, h1, h2]
              simp only [evalInt, valEq, Expr.wert, Compare.eval]
          | ge =>
              simp only [formOfExprLayer, hleft, hright] at h
              cases h
              simp only [holdsBool, evalInt, valEq, h1, h2]
              simp only [evalInt, valEq, Expr.wert, Compare.eval]

/-- The packaged statement of formula translation soundness. -/
def FormTranslationAussage : Prop :=
  ∀ (old : Bool) {scope : Scope} {e : Expr scope .bool}, FormExprShape e →
    ∀ (ρ : Umgebung scope) {f : Form},
      formOfExprLayer old e = some f →
        holdsBool (envOfUmgebung scope ρ) f = (e.wert ρ)

theorem formOfExprLayer_sound_aussage : FormTranslationAussage := by
  intro old scope e hs ρ f h
  exact formOfExprLayer_sound old hs ρ h

end Gabbro.Core.Annahme.Klausel.Vc
