/-
  File:      core/Core/Annahme/Klausel/Vc/TermSound.lean
  Subject:   Soundness of the translation of source expressions into clause terms.

  Under the bridge's slot agreement, a translated term evaluates to exactly the clause value
  of the source expression. The theorem covers every construct the term layer translates,
  including bounded multiplication and bounded array selection. Comparisons and Boolean
  connectives are translated by the formula layer.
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
  cases v

/-- **Term translation soundness**: for both snapshots, a translated term evaluates in the
    clause assignment built from one runtime environment to the clause value of the source
    expression in that same environment. -/
def TermTranslationAussage : Prop :=
  ∀ (old : Bool) {scope : Scope} {ty : Ty .value} (e : Expr scope ty)
    (ρ : Umgebung scope) {t : Term},
    termOfExprLayer old e = some t →
      evalTerm (envOfUmgebung scope ρ) t = valOfWert ty (e.wert ρ)

theorem termOfExprLayer_sound (old : Bool) {scope : Scope} {ty : Ty .value}
    (e : Expr scope ty) (ρ : Umgebung scope) (t : Term)
    (h : termOfExprLayer old e = some t) :
    evalTerm (envOfUmgebung scope ρ) t = valOfWert ty (e.wert ρ) :=
  match e with
  | .lit value => by
      simp only [termOfExprLayer] at h
      cases h
      simp only [evalTerm, Expr.wert, Zahl.literal]
      rw [valOfWert_int]
  | .negativeLit magnitude => by
      simp only [termOfExprLayer] at h
      cases h
      simp only [evalTerm, Expr.wert, Zahl.literal]
      rw [valOfWert_int]
  | .trueLit => by
      simp only [termOfExprLayer] at h
      cases h
      rw [valOfWert_bool]
      rfl
  | .falseLit => by
      simp only [termOfExprLayer] at h
      cases h
      rw [valOfWert_bool]
      rfl
  | .variable ref visible ordinary => by
      simp only [termOfExprLayer] at h
      cases htb : ref.binding.type with
      | int lo hi =>
          by_cases hold : old
          · simp only [htb, hold] at h
            cases h
            simp only [envOfUmgebung, envPair, evalTerm]
            rw [getAt_valsOfScope, valOfWert_int]
          · simp only [htb, hold] at h
            cases h
            simp only [envOfUmgebung, envPair, evalTerm]
            rw [getAt_valsOfScope, valOfWert_int]
      | bool =>
          by_cases hold : old
          · simp only [htb, hold] at h
            cases h
          · simp only [htb, hold] at h
            cases h
            simp only [envOfUmgebung, envPair, evalTerm]
            rw [getAt_valsOfScope, valOfWert_bool]
      | array element count =>
          by_cases hold : old
          · simp only [htb, hold] at h
            cases h
          · simp only [htb, hold] at h
            cases h
            simp only [envOfUmgebung, envPair, evalTerm]
            rw [getAt_valsOfScope, valOfWert_array]
      | _ =>
          simp only [htb] at h
          cases h
  | .neg operand => by
      cases hn : termOfExprLayer old operand with
      | none =>
          simp only [termOfExprLayer, hn] at h
          cases h
      | some t' =>
          simp only [termOfExprLayer, hn] at h
          cases h
          have heq := termOfExprLayer_sound old operand ρ t' hn
          rw [evalTerm, heq]
          repeat rw [valOfWert_int]
          simp only [Zahl.neg]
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
              have hl' := termOfExprLayer_sound old left ρ tl hl
              have hr' := termOfExprLayer_sound old right ρ tr hr
              rw [evalTerm, hl', hr']
              simp only [Expr.wert, Arith.auswerten, Arith.result, Arith.bounds]
              repeat rw [valOfWert_int]
      | sub =>
          cases hl : termOfExprLayer old left with
          | none => simp only [termOfExprLayer, hl] at h; cases h
          | some tl =>
            cases hr : termOfExprLayer old right with
            | none => simp only [termOfExprLayer, hl, hr] at h; cases h
            | some tr =>
              simp only [termOfExprLayer, hl, hr] at h
              cases h
              have hl' := termOfExprLayer_sound old left ρ tl hl
              have hr' := termOfExprLayer_sound old right ρ tr hr
              rw [evalTerm, hl']
              rw [evalTerm]
              rw [hr']
              simp only [Expr.wert, Arith.auswerten, Arith.result, Arith.bounds]
              repeat rw [valOfWert_int]
      | mul =>
          cases hl : termOfExprLayer old left with
          | none => simp only [termOfExprLayer, hl] at h; cases h
          | some tl =>
            cases hr : termOfExprLayer old right with
            | none => simp only [termOfExprLayer, hl, hr] at h; cases h
            | some tr =>
              simp only [termOfExprLayer, hl, hr] at h
              cases h
              have hl' := termOfExprLayer_sound old left ρ tl hl
              have hr' := termOfExprLayer_sound old right ρ tr hr
              rw [evalTerm, hl', hr']
              simp only [Expr.wert, Arith.auswerten, Arith.result, Arith.bounds]
              repeat rw [valOfWert_int]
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
            have hb' := termOfExprLayer_sound false base ρ tb hb
            have hi' := termOfExprLayer_sound false index ρ ti hi
            rw [evalTerm, hb', hi']
            rw [valOfWert_array, valOfWert_int]
            change Option.getD (getAt (((index.wert ρ).wert - 0).toNat)
                ((base.wert ρ).toArray.toList.map (valOfWert _))) (.int 0) =
              valOfWert _ ((base.wert ρ)[(indexPosition (index.wert ρ) lower upper).val]' 
                (indexPosition (index.wert ρ) lower upper).isLt)
            have hpos : (indexPosition (index.wert ρ) lower upper).val =
                ((index.wert ρ).wert).toNat := rfl
            rw [Int.sub_zero, ← hpos]
            rw [getAt_vec_map (base.wert ρ) (valOfWert _)
              _ (indexPosition (index.wert ρ) lower upper).isLt]
            rfl
  | _ => by
      simp only [termOfExprLayer] at h
      cases h

theorem termOfExpr_sound : TermTranslationAussage := by
  intro old scope ty e ρ t h
  exact termOfExprLayer_sound old e ρ t h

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

(End of file - total 241 lines)
