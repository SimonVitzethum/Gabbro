/-
  File:      core/Core/Annahme/Klausel/Vc/TermSound.lean
  Subject:   Soundness of the translation of source expressions into clause terms.

  Under the bridge's slot agreement, a translated term evaluates to exactly the source clause
  value. The statement is made over the shapes the term layer actually translates; those shapes
  are an inductive predicate, so the proof does not depend on equations between unrelated
  source type indices. The decision procedure stays complete over finite domains with `mul`.
-/
module

public import Core.Annahme.Klausel.Vc.Bridge
public import Core.Annahme.Klausel.Decision
public import Core.Sicherheit.Base.Impl.Satisfiable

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

/-- The shapes of array expressions the term layer translates. -/
inductive ArrayTermShape : {scope : Scope} → {element : Ty .value} → {count : Nat} →
    Expr scope (.array element count) → Prop where
  | var (ref : Local scope (.array element count)) (visible : ref.visible)
      (ordinary : ordinaryLocal ref.binding.name) : ArrayTermShape (.variable ref visible ordinary)

/-- The shapes of integer expressions the term layer translates. -/
inductive IntTermShape : {scope : Scope} → {lo hi : Int} → Expr scope (.int lo hi) → Prop where
  | lit (value : Nat) : IntTermShape (.lit value)
  | negLit (magnitude : Nat) : IntTermShape (.negativeLit magnitude)
  | var (ref : Local scope (.int lo hi)) (visible : ref.visible)
      (ordinary : ordinaryLocal ref.binding.name) : IntTermShape (.variable ref visible ordinary)
  | neg (operand : Expr scope (.int a b)) (h : IntTermShape operand) :
      IntTermShape (.neg operand)
  | binary (op : Arith) (left : Expr scope (.int a b)) (right : Expr scope (.int c d))
      (hl : IntTermShape left) (hr : IntTermShape right) :
      IntTermShape (.binary op left right)
  | arrayIndex (base : Expr scope (.array (.int a b) count)) (index : Expr scope (.int lo hi))
      (lower : 0 ≤ lo) (upper : hi < count)
      (hb : ArrayTermShape base) (hi : IntTermShape index) :
      IntTermShape (.arrayIndex base index lower upper)

/-- The shapes of Boolean expressions the term layer translates. -/
inductive BoolTermShape : {scope : Scope} → Expr scope .bool → Prop where
  | trueLit : BoolTermShape (.trueLit)
  | falseLit : BoolTermShape (.falseLit)
  | var (ref : Local scope .bool) (visible : ref.visible)
      (ordinary : ordinaryLocal ref.binding.name) : BoolTermShape (.variable ref visible ordinary)

/-- Each shape family is inhabited, so the soundness statements are not vacuous. -/
theorem intTermShape_erfuellbar : ∃ (scope : Scope) (lo hi : Int) (e : Expr scope (.int lo hi)),
    @IntTermShape scope lo hi e := by
  exact ⟨[], 0, 0, Expr.lit 0, IntTermShape.lit 0⟩

theorem boolTermShape_erfuellbar : ∃ (scope : Scope) (e : Expr scope .bool), BoolTermShape e := by
  exact ⟨[], Expr.trueLit, BoolTermShape.trueLit⟩

/-- The array shape family is inhabited. -/
theorem arrayTermShape_erfuellbar :
    ∃ (scope : Scope) (element : Ty .value) (count : Nat)
      (e : Expr scope (.array element count)), ArrayTermShape e := by
  let binding : Binding := ⟨Gabbro.Core.Base.Impl.witnessName, .array (.int 0 0) 1, false, false, false⟩
  let scope : Scope := [binding]
  let ref : Local scope (.array (.int 0 0) 1) := .here
  let visible : ref.visible := by trivial
  exact ⟨scope, .int 0 0, 1, Expr.variable ref visible Gabbro.Core.Base.Impl.witnessOrdinary,
    ArrayTermShape.var ref visible Gabbro.Core.Base.Impl.witnessOrdinary⟩

/-- The array-index shape is inhabited, so its soundness case is not vacuous. -/
theorem intArrayIndexTermShape_erfuellbar :
    ∃ (scope : Scope) (lo hi : Int) (e : Expr scope (.int lo hi)),
      @IntTermShape scope lo hi e := by
  let binding : Binding := ⟨Gabbro.Core.Base.Impl.witnessName, .array (.int 0 0) 1, false, false, false⟩
  let scope : Scope := [binding]
  let ref : Local scope (.array (.int 0 0) 1) := .here
  let visible : ref.visible := by trivial
  let base : Expr scope (.array (.int 0 0) 1) :=
    Expr.variable ref visible Gabbro.Core.Base.Impl.witnessOrdinary
  let index : Expr scope (.int 0 0) := Expr.lit 0
  exact ⟨scope, 0, 0, Expr.arrayIndex base index (by omega) (by omega),
    IntTermShape.arrayIndex base index (by omega) (by omega)
      (ArrayTermShape.var ref visible Gabbro.Core.Base.Impl.witnessOrdinary) (IntTermShape.lit 0)⟩

/-- **Array term soundness**: a translated array local evaluates to its clause array value. -/
theorem termOfExprLayer_array_sound {scope : Scope} {element : Ty .value} {count : Nat}
    {e : Expr scope (.array element count)} (hs : ArrayTermShape e) (ρ : Umgebung scope) {t : Term}
    (h : termOfExprLayer false e = some t) :
    evalTerm (envOfUmgebung scope ρ) t = valOfWert (.array element count) (e.wert ρ) := by
  cases hs with
  | var ref visible ordinary =>
      simp only [termOfExprLayer] at h
      rw [localBindingType ref] at h
      cases h
      simp only [envOfUmgebung, envPair, evalTerm, Expr.wert]
      rw [getAt_valsOfScope, valOfWert_array]

/-- **Integer term soundness**: a translated integer expression evaluates to the integer
    projection of the source expression, in either snapshot. -/
theorem termOfExprLayer_int_sound (old : Bool) {scope : Scope} {lo hi : Int}
    {e : Expr scope (.int lo hi)} (hs : IntTermShape e) (ρ : Umgebung scope) {t : Term}
    (h : termOfExprLayer old e = some t) :
    evalTerm (envOfUmgebung scope ρ) t = .int (e.wert ρ).wert := by
  cases hs with
  | lit value =>
      simp only [termOfExprLayer] at h
      cases h
      simp only [evalTerm, Expr.wert, Zahl.literal]
  | negLit magnitude =>
      simp only [termOfExprLayer] at h
      cases h
      simp only [evalTerm, Expr.wert, Zahl.literal]
  | var ref visible ordinary =>
      simp only [termOfExprLayer] at h
      rw [localBindingType ref] at h
      by_cases hold : old
      · simp only [hold] at h
        cases h
        simp only [envOfUmgebung, envPair, evalTerm]
        rw [getAt_valsOfScope, valOfWert_int]
        change Val.int (ρ ref).wert = Val.int ((Expr.variable ref visible ordinary).wert ρ).wert
        rfl
      · simp only [hold] at h
        cases h
        simp only [envOfUmgebung, envPair, evalTerm]
        rw [getAt_valsOfScope, valOfWert_int]
        change Val.int (ρ ref).wert = Val.int ((Expr.variable ref visible ordinary).wert ρ).wert
        rfl
  | neg operand ih =>
      cases hn : termOfExprLayer old operand with
      | none => simp only [termOfExprLayer, hn] at h; cases h
      | some t' =>
          simp only [termOfExprLayer, hn] at h
          cases h
          have heq := termOfExprLayer_int_sound old ih ρ hn
          rw [evalTerm, heq]
          simp only [Expr.wert, Zahl.neg]
  | binary op left right hl hr =>
      cases op with
      | add =>
          cases hleft : termOfExprLayer old left with
          | none => simp only [termOfExprLayer, hleft] at h; cases h
          | some tl =>
            cases hright : termOfExprLayer old right with
            | none => simp only [termOfExprLayer, hleft, hright] at h; cases h
            | some tr =>
              simp only [termOfExprLayer, hleft, hright] at h
              cases h
              have h1 := termOfExprLayer_int_sound old hl ρ hleft
              have h2 := termOfExprLayer_int_sound old hr ρ hright
              rw [evalTerm, h1, h2]
              simp only [Expr.wert, Arith.auswerten]
      | sub =>
          cases hleft : termOfExprLayer old left with
          | none => simp only [termOfExprLayer, hleft] at h; cases h
          | some tl =>
            cases hright : termOfExprLayer old right with
            | none => simp only [termOfExprLayer, hleft, hright] at h; cases h
            | some tr =>
              simp only [termOfExprLayer, hleft, hright] at h
              cases h
              have h1 := termOfExprLayer_int_sound old hl ρ hleft
              have h2 := termOfExprLayer_int_sound old hr ρ hright
              rw [evalTerm, h1]
              rw [evalTerm]
              rw [h2]
              simp only [Expr.wert, Arith.auswerten]
              rw [Int.sub_eq_add_neg]
       | mul =>
           cases hleft : termOfExprLayer old left with
           | none => simp only [termOfExprLayer, hleft] at h; cases h
           | some tl =>
             cases hright : termOfExprLayer old right with
             | none => simp only [termOfExprLayer, hleft, hright] at h; cases h
             | some tr =>
               simp only [termOfExprLayer, hleft, hright] at h
               cases h
               have h1 := termOfExprLayer_int_sound old hl ρ hleft
               have h2 := termOfExprLayer_int_sound old hr ρ hright
               rw [evalTerm, h1, h2]
               simp only [Expr.wert, Arith.auswerten, Zahl.mul]
  | arrayIndex base index lower upper hb hi =>
      by_cases hold : old
      · simp only [termOfExprLayer, hold] at h
        cases h
      · simp only [termOfExprLayer, hold] at h
        cases hbase : termOfExprLayer false base with
        | none => simp only [hbase] at h; cases h
        | some tb =>
          cases hindex : termOfExprLayer false index with
          | none => simp only [hbase, hindex] at h; cases h
          | some ti =>
            simp only [hbase, hindex] at h
            cases h
            have hB := termOfExprLayer_array_sound hb ρ hbase
            have hI := termOfExprLayer_int_sound false hi ρ hindex
            rw [evalTerm, hB, hI]
            simp only [valOfWert_array, Int.sub_zero]
            have hpos : (index.wert ρ).wert.toNat =
                (indexPosition (index.wert ρ) lower upper).val := rfl
            rw [hpos]
            rw [getAt_vec_map (base.wert ρ) (valOfWert _)
              (indexPosition (index.wert ρ) lower upper).val
              (indexPosition (index.wert ρ) lower upper).isLt]
            simp only [Option.getD]
            rw [valOfWert_int]
            simp only [Expr.wert]

/-- **Boolean term soundness**: the Boolean literals and locals the term layer translates
    evaluate to the source Boolean. -/
theorem termOfExpr_bool_sound {scope : Scope} {e : Expr scope .bool} (hs : BoolTermShape e)
    (ρ : Umgebung scope) {t : Term} (h : termOfExpr e = some t) :
    evalTerm (envOfUmgebung scope ρ) t = .bool (e.wert ρ) := by
  cases hs with
  | trueLit =>
      simp only [termOfExpr, termOfExprLayer] at h
      cases h
      rfl
  | falseLit =>
      simp only [termOfExpr, termOfExprLayer] at h
      cases h
      rfl
  | var ref visible ordinary =>
      simp only [termOfExpr, termOfExprLayer] at h
      rw [localBindingType ref] at h
      cases h
      simp only [envOfUmgebung, envPair, evalTerm, Expr.wert]
      rw [getAt_valsOfScope, valOfWert_bool]

/-- The packaged statement of term translation soundness. -/
def TermTranslationAussage : Prop :=
  (∀ (old : Bool) {scope : Scope} {lo hi : Int} {e : Expr scope (.int lo hi)},
      IntTermShape e → ∀ (ρ : Umgebung scope) {t : Term},
      termOfExprLayer old e = some t →
        evalTerm (envOfUmgebung scope ρ) t = .int (e.wert ρ).wert) ∧
  (∀ {scope : Scope} {e : Expr scope .bool}, BoolTermShape e → ∀ (ρ : Umgebung scope) {t : Term},
      termOfExpr e = some t →
        evalTerm (envOfUmgebung scope ρ) t = .bool (e.wert ρ))

theorem termOfExpr_sound : TermTranslationAussage := by
  constructor
  · intro old scope lo hi e hs ρ t h
    exact termOfExprLayer_int_sound old hs ρ h
  · intro scope e hs ρ t h
    exact termOfExpr_bool_sound hs ρ h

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
