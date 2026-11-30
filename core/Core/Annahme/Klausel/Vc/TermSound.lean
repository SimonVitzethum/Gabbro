/-
  File:      core/Core/Annahme/Klausel/Vc/TermSound.lean
  Subject:   Soundness of the translation of source expressions into clause terms.

  Under the named slot agreement of the bridge, a translated term evaluates to exactly the
  clause value of the source expression. The theorem covers every construct the term layer
  translates, including bounded multiplication; the translation of a comparison or a Boolean
  connective lives in the formula layer and is proved there.
-/
module

public import Core.Annahme.Klausel.Vc.Bridge

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vc

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme.Klausel

/-- The bridge's `getAt` agrees with the standard list element lookup. -/
theorem getAt_eq_getElem? {α : Type} (k : Nat) (xs : List α) : getAt k xs = xs[k]? := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
      cases k with
      | zero => rfl
      | succ k => exact ih k

/-- Selecting from the clause value of a vector recovers the mapped element, for every in-range
    index. -/
theorem getAt_vec_map {α β : Type} {n : Nat} (v : Vector α n) (f : α → β) (k : Nat)
    (hk : k < n) : getAt k (v.toArray.toList.map f) = some (f (v[k])) := by
  have hv : v.toArray.toList = v.toList := by cases v; rfl
  rw [hv]
  rw [← Vector.toList_map]
  rw [getAt_eq_getElem?]
  rw [List.getElem?_eq_getElem (by simpa using hk)]
  exact congrArg some (Vector.getElem_map v f hk)

/-- **Term translation soundness**: for both snapshots, a translated term evaluates in the
    clause assignment built from one runtime environment to the clause value of the source
    expression in that same environment. -/
def TermTranslationAussage : Prop :=
  ∀ (old : Bool) {scope : Scope} {ty : Ty .value} (e : Expr scope ty)
    (ρ : Umgebung scope) {t : Term},
    termOfExprLayer old e = some t →
      evalTerm (envOfUmgebung scope ρ) t = valOfWert ty (e.wert ρ)

theorem termOfExpr_sound : TermTranslationAussage := by
  intro old scope ty e
  induction e generalizing old with
  | lit value => by
      intro ρ t h
      simp only [termOfExprLayer] at h
      cases h
      rfl
  | negativeLit magnitude => by
      intro ρ t h
      simp only [termOfExprLayer] at h
      cases h
      rfl
  | trueLit => by
      intro ρ t h
      simp only [termOfExprLayer] at h
      cases h
      rfl
  | falseLit => by
      intro ρ t h
      simp only [termOfExprLayer] at h
      cases h
      rfl
  | variable ref visible ordinary => by
      intro ρ t h
      have hty : ty = ref.binding.type := (local_binding_type ref).symm
      rw [hty]
      change evalTerm (envOfUmgebung scope ρ) t = valOfWert ref.binding.type (ρ ref)
      cases htb : ref.binding.type with
      | int lo hi =>
          by_cases hold : old
          · subst old
            simp only [termOfExprLayer, hold] at h
            cases h
            simp only [envOfUmgebung, envPair, evalTerm]
            rw [getAt_valsOfScope]
            simp only [valOfWert]
          · simp only [termOfExprLayer, hold] at h
            cases h
            simp only [envOfUmgebung, envPair, evalTerm]
            rw [getAt_valsOfScope]
            simp only [valOfWert]
      | bool =>
          by_cases hold : old
          · simp only [termOfExprLayer, hold] at h
            cases h
          · simp only [termOfExprLayer, hold] at h
            cases h
            simp only [envOfUmgebung, envPair, evalTerm]
            rw [getAt_valsOfScope]
            simp only [valOfWert]
      | array element count =>
          by_cases hold : old
          · simp only [termOfExprLayer, hold] at h
            cases h
          · simp only [termOfExprLayer, hold] at h
            cases h
            simp only [envOfUmgebung, envPair, evalTerm]
            rw [getAt_valsOfScope]
            simp only [valOfWert]
      | _ =>
          simp only [termOfExprLayer, htb] at h
          cases h
  | neg operand ih => by
      intro ρ t h
      cases hn : termOfExprLayer old operand with
      | none =>
          simp only [termOfExprLayer, hn] at h
          cases h
      | some t' =>
          simp only [termOfExprLayer, hn] at h
          cases h
          have heq := ih old ρ t' hn
          rw [evalTerm, heq]
          rfl
  | binary op left right ihl ihr => by
      intro ρ t h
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
              have hl' := ihl old ρ tl hl
              have hr' := ihr old ρ tr hr
              rw [evalTerm, hl', hr']
              rfl
      | sub =>
          cases hl : termOfExprLayer old left with
          | none => simp only [termOfExprLayer, hl] at h; cases h
          | some tl =>
            cases hr : termOfExprLayer old right with
            | none => simp only [termOfExprLayer, hl, hr] at h; cases h
            | some tr =>
              simp only [termOfExprLayer, hl, hr] at h
              cases h
              have hl' := ihl old ρ tl hl
              have hr' := ihr old ρ tr hr
              rw [evalTerm, hl', hr']
              rfl
      | mul =>
          cases hl : termOfExprLayer old left with
          | none => simp only [termOfExprLayer, hl] at h; cases h
          | some tl =>
            cases hr : termOfExprLayer old right with
            | none => simp only [termOfExprLayer, hl, hr] at h; cases h
            | some tr =>
              simp only [termOfExprLayer, hl, hr] at h
              cases h
              have hl' := ihl old ρ tl hl
              have hr' := ihr old ρ tr hr
              rw [evalTerm, hl', hr']
              rfl
  | arrayIndex base index lower upper ihb ihi => by
      intro ρ t h
      by_cases hold : old
      · subst old
        simp only [termOfExprLayer] at h
        cases h
      · cases hb : termOfExprLayer false base with
        | none => simp only [termOfExprLayer, hold, hb] at h; cases h
        | some tb =>
          cases hi : termOfExprLayer false index with
          | none => simp only [termOfExprLayer, hold, hb, hi] at h; cases h
          | some ti =>
            simp only [termOfExprLayer, hold, hb, hi] at h
            cases h
            have hb' := ihb false ρ tb hb
            have hi' := ihi false ρ ti hi
            rw [evalTerm, hb', hi']
            simp only [valOfWert]
            have hpos : (indexPosition (index.wert ρ) lower upper).val =
                ((index.wert ρ).wert).toNat := rfl
            rw [Int.sub_zero, ← hpos]
            rw [getAt_vec_map (base.wert ρ) (valOfWert _)
              _ (indexPosition (index.wert ρ) lower upper).isLt]
            rfl
  | _ => by
      intro ρ t h
      simp only [termOfExprLayer] at h
      cases h

/-- Multiplication over the finite domain is still decided completely. The decision procedure
    enumerates assignments, so its soundness and witness soundness do not depend on the term
    constructors; the new term is therefore covered by the same two theorems. -/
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

(End of file - total 213 lines)
