/-
  File:      core/Core/Annahme/Klausel/Vc/TermSound.lean
  Subject:   Soundness of the translation of source expressions into clause terms.

  Under the bridge's slot agreement, a translated term evaluates to exactly the clause value
  of the source expression. The int fragment covers both snapshots (the old snapshot is used by
  loop measures), the Boolean fragment covers the current snapshot used by conditions. The
  decision procedure stays complete over finite domains with multiplication added.
-/
module

public import Core.Annahme.Klausel.Vc.Bridge
public import Core.Annahme.Klausel.Decision

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vc

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme.Klausel

/-- The type index of a local equals the type of the binding it resolves to. -/
theorem localBindingType (ref : Local scope type) : ref.binding.type = type := by
  induction ref with
  | here => rfl
  | there ref ih => exact ih

/-- The bridge's `getAt` agrees with the standard list element lookup. -/
theorem getAt_eq_getElem? {α : Type} (k : Nat) (xs : List α) : getAt k xs = xs[k]? := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
      cases k with
      | zero => rfl
      | succ k => exact ih k

/-- Selecting from a list map at an in-range index recovers the mapped element. -/
theorem getAt_map_eq {α β : Type} (k : Nat) (f : α → β) (xs : List α) (hk : k < xs.length) :
    getAt k (xs.map f) = some (f (xs[k])) := by
  rw [getAt_eq_getElem?]
  rw [List.getElem?_eq_getElem (by simpa using hk)]
  rw [List.getElem_map]

/-- Selecting from the clause value of a vector recovers the mapped element. -/
theorem getAt_vec_map {α β : Type} {n : Nat} (v : Vector α n) (f : α → β) (k : Nat)
    (hk : k < n) : getAt k (v.toArray.toList.map f) = some (f (v[k])) := by
  have hvlen : (v.toArray.toList).length = n := by
    simpa using v.2
  rw [getAt_map_eq k f v.toArray.toList (by simpa [hvlen] using hk)]
  congr 1

/-- The array locals the term layer translates evaluate to their clause array value. -/
theorem termOfExprLayer_array_sound {scope : Scope} {element : Ty .value} {count : Nat}
    (e : Expr scope (.array element count)) (ρ : Umgebung scope) (t : Term)
    (h : termOfExprLayer false e = some t) :
    evalTerm (envOfUmgebung scope ρ) t = valOfWert (.array element count) (e.wert ρ) :=
  match e with
  | .variable ref visible ordinary => by
      simp only [termOfExprLayer] at h
      rw [localBindingType ref] at h
      cases h
      simp only [envOfUmgebung, envPair, evalTerm, Expr.wert]
      rw [getAt_valsOfScope, valOfWert_array]
      rfl
  | .not _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .div _ _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .compare _ _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .logic _ _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .arrayValue _ _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .tupleValue _ _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .tupleField _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .recordValue _ _ _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .recordField _ _ _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .variantValue _ _ _ _ _ _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .textLiteral _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .textConcat _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .textIndex _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .substring _ _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .textLength _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .optionIsSome _ _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .lit _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .binary _ _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .negativeLit _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .trueLit  => by
      simp only [termOfExprLayer] at h
      cases h
  | .falseLit  => by
      simp only [termOfExprLayer] at h
      cases h

/-- **Integer term soundness**: a translated integer expression evaluates to the integer
    projection of the source expression, in either snapshot. -/
theorem termOfExprLayer_int_sound (old : Bool) {scope : Scope} {lo hi : Int}
    (e : Expr scope (.int lo hi)) (ρ : Umgebung scope) (t : Term)
    (h : termOfExprLayer old e = some t) :
    evalTerm (envOfUmgebung scope ρ) t = .int (e.wert ρ).wert :=
  match e with
  | .lit value => by
      simp only [termOfExprLayer] at h
      cases h
      simp only [evalTerm, Expr.wert, Zahl.literal]
  | .negativeLit magnitude => by
      simp only [termOfExprLayer] at h
      cases h
      simp only [evalTerm, Expr.wert, Zahl.literal]
  | .variable ref visible ordinary => by
      simp only [termOfExprLayer] at h
      rw [localBindingType ref] at h
      by_cases hold : old
      · simp only [hold] at h
        cases h
        simp only [envOfUmgebung, envPair, evalTerm]
        rw [getAt_valsOfScope, valOfWert_int]
        change Val.int (ρ ref).wert =
          Val.int ((Expr.variable ref visible ordinary).wert ρ).wert
        rfl
      · simp only [hold] at h
        cases h
        simp only [envOfUmgebung, envPair, evalTerm]
        rw [getAt_valsOfScope, valOfWert_int]
        change Val.int (ρ ref).wert =
          Val.int ((Expr.variable ref visible ordinary).wert ρ).wert
        rfl
  | .neg operand => by
      cases hn : termOfExprLayer old operand with
      | none => simp only [termOfExprLayer, hn] at h; cases h
      | some t' =>
          simp only [termOfExprLayer, hn] at h
          cases h
          have ih := termOfExprLayer_int_sound old operand ρ t' hn
          rw [evalTerm, ih]
          simp only [Expr.wert, Zahl.neg]
  | .binary op left right => by
      cases op with
      | add =>
          cases hl : termOfExprLayer old left with
          | none => simp only [termOfExprLayer, hl] at h; cases h
          | some tl =>
            cases hr : termOfExprLayer old right with
            | none => simp only [termOfExprLayer, hl, hr] at h; cases h
            | some tr =>
              simp only [termOfExprLayer, hl, hr] at h
              cases h
              have hl' := termOfExprLayer_int_sound old left ρ tl hl
              have hr' := termOfExprLayer_int_sound old right ρ tr hr
              rw [evalTerm, hl', hr']
              simp only [Expr.wert, Arith.auswerten]
      | sub =>
          cases hl : termOfExprLayer old left with
          | none => simp only [termOfExprLayer, hl] at h; cases h
          | some tl =>
            cases hr : termOfExprLayer old right with
            | none => simp only [termOfExprLayer, hl, hr] at h; cases h
            | some tr =>
              simp only [termOfExprLayer, hl, hr] at h
              cases h
              have hl' := termOfExprLayer_int_sound old left ρ tl hl
              have hr' := termOfExprLayer_int_sound old right ρ tr hr
              rw [evalTerm, hl']
              rw [evalTerm]
              rw [hr']
              simp only [Expr.wert, Arith.auswerten]
              rw [Int.sub_eq_add_neg]
      | mul =>
          cases hl : termOfExprLayer old left with
          | none => simp only [termOfExprLayer, hl] at h; cases h
          | some tl =>
            cases hr : termOfExprLayer old right with
            | none => simp only [termOfExprLayer, hl, hr] at h; cases h
            | some tr =>
              simp only [termOfExprLayer, hl, hr] at h
              cases h
              have hl' := termOfExprLayer_int_sound old left ρ tl hl
              have hr' := termOfExprLayer_int_sound old right ρ tr hr
              rw [evalTerm, hl', hr']
              simp only [Expr.wert, Arith.auswerten, Zahl.mul]
  | .arrayIndex base index lower upper => by
      by_cases hold : old
      · simp only [termOfExprLayer, hold] at h
        cases h
      · cases hb : termOfExprLayer false base with
        | none => simp only [termOfExprLayer, hold, hb] at h; cases h
        | some tb =>
          cases hi : termOfExprLayer false index with
          | none => simp only [termOfExprLayer, hold, hb, hi] at h; cases h
          | some ti =>
            simp only [termOfExprLayer, hold, hb, hi] at h
            cases h
            have hb' := termOfExprLayer_array_sound base ρ tb hb
            have hi' := termOfExprLayer_int_sound false index ρ ti hi
            rw [evalTerm, hb', hi']
            rw [valOfWert_array]
            change Option.getD (getAt (((index.wert ρ).wert - 0).toNat)
              ((base.wert ρ).toArray.toList.map (valOfWert _))) (.int 0) =
                .int ((base.wert ρ)[(indexPosition (index.wert ρ) lower upper).val]'
                  (indexPosition (index.wert ρ) lower upper).isLt).wert
            rw [Int.sub_zero]
            rw [getAt_vec_map (base.wert ρ) (valOfWert _)
              _ (indexPosition (index.wert ρ) lower upper).isLt]
            rfl
  | .not _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .div _ _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .compare _ _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .logic _ _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .arrayValue _ _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .tupleValue _ _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .tupleField _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .recordValue _ _ _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .recordField _ _ _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .variantValue _ _ _ _ _ _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .textLiteral _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .textConcat _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .textIndex _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .substring _ _ _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .textLength _ => by
      simp only [termOfExprLayer] at h
      cases h
  | .optionIsSome _ _ _ => by
      simp only [termOfExprLayer] at h
      cases h

/-- **Boolean term soundness**: the Boolean literals and locals the term layer translates
    evaluate to the source Boolean. -/
theorem termOfExpr_bool_sound {scope : Scope} (e : Expr scope .bool) (ρ : Umgebung scope)
    (t : Term) (h : termOfExpr e = some t) :
    evalTerm (envOfUmgebung scope ρ) t = .bool (e.wert ρ) :=
  match e with
  | .trueLit => by
      simp only [termOfExpr, termOfExprLayer] at h
      cases h
      rfl
  | .falseLit => by
      simp only [termOfExpr, termOfExprLayer] at h
      cases h
      rfl
  | .variable ref visible ordinary => by
      simp only [termOfExpr, termOfExprLayer] at h
      rw [localBindingType ref] at h
      cases h
      simp only [envOfUmgebung, envPair, evalTerm, Expr.wert]
      rw [getAt_valsOfScope, valOfWert_bool]
      rfl
  | .not _ => by
      simp only [termOfExpr, termOfExprLayer] at h
      cases h
  | .div _ _ _ => by
      simp only [termOfExpr, termOfExprLayer] at h
      cases h
  | .compare _ _ _ => by
      simp only [termOfExpr, termOfExprLayer] at h
      cases h
  | .logic _ _ _ => by
      simp only [termOfExpr, termOfExprLayer] at h
      cases h
  | .arrayValue _ _ _ => by
      simp only [termOfExpr, termOfExprLayer] at h
      cases h
  | .tupleValue _ _ _ => by
      simp only [termOfExpr, termOfExprLayer] at h
      cases h
  | .tupleField _ _ => by
      simp only [termOfExpr, termOfExprLayer] at h
      cases h
  | .recordValue _ _ _ _ => by
      simp only [termOfExpr, termOfExprLayer] at h
      cases h
  | .recordField _ _ _ _ => by
      simp only [termOfExpr, termOfExprLayer] at h
      cases h
  | .variantValue _ _ _ _ _ _ _ => by
      simp only [termOfExpr, termOfExprLayer] at h
      cases h
  | .textLiteral _ => by
      simp only [termOfExpr, termOfExprLayer] at h
      cases h
  | .textConcat _ _ => by
      simp only [termOfExpr, termOfExprLayer] at h
      cases h
  | .textIndex _ _ => by
      simp only [termOfExpr, termOfExprLayer] at h
      cases h
  | .substring _ _ _ => by
      simp only [termOfExpr, termOfExprLayer] at h
      cases h
  | .textLength _ => by
      simp only [termOfExpr, termOfExprLayer] at h
      cases h
  | .optionIsSome _ _ _ => by
      simp only [termOfExpr, termOfExprLayer] at h
      cases h
  | .lit _ => by
      simp only [termOfExpr, termOfExprLayer] at h
      cases h
  | .binary _ _ _ => by
      simp only [termOfExpr, termOfExprLayer] at h
      cases h
  | .negativeLit _ => by
      simp only [termOfExpr, termOfExprLayer] at h
      cases h

/-- The packaged statement of term translation soundness. -/
def TermTranslationAussage : Prop :=
  (∀ (old : Bool) {scope : Scope} {lo hi : Int} (e : Expr scope (.int lo hi))
      (ρ : Umgebung scope) {t : Term},
      termOfExprLayer old e = some t →
        evalTerm (envOfUmgebung scope ρ) t = .int (e.wert ρ).wert) ∧
  (∀ {scope : Scope} (e : Expr scope .bool) (ρ : Umgebung scope) {t : Term},
      termOfExpr e = some t →
        evalTerm (envOfUmgebung scope ρ) t = .bool (e.wert ρ))

theorem termOfExpr_sound : TermTranslationAussage := by
  constructor
  · intro old scope lo hi e ρ t h
    exact termOfExprLayer_int_sound old e ρ t h
  · intro scope e ρ t h
    exact termOfExpr_bool_sound e ρ t h

/-- Multiplication over the finite domain is still decided completely. The decision procedure
    enumerates assignments, so its soundness and witness soundness do not depend on the term
    constructors; the new term is covered by the same two theorems. -/
def MulDecidableAussage : Prop :=
  ∀ φ : Formula,
    (decide φ = .valid → ∀ e : Env, e ∈ environments φ.sig → Holds e φ) ∧
    (∀ e : Env, decide φ = .counterexample e → e ∈ environments φ.sig ∧ ¬ Holds e φ)

theorem mulDecidable : MulDecidableAussage := by
  intro φ
  exact ⟨decide_sound φ, decide_counterexample φ⟩

/-- A tiny closed product formula is decided over its finite domain. -/
def mulFormula : Formula :=
  ⟨⟨[.int 0 1, .int 0 1], []⟩,
    .leF (.intMul (.intVar 0) (.intVar 1)) (.intLit 1)⟩

theorem mul_formula_accepted : decide mulFormula = .valid := by
  rfl

end Gabbro.Core.Annahme.Klausel.Vc

