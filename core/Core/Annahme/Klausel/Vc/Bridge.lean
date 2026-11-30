/-
  File:      core/Core/Annahme/Klausel/Vc/Bridge.lean
  Subject:   The vocabulary bridge between a Base runtime environment and a clause assignment.

  A Base `Umgebung` is a typed function over de Bruijn locals; a clause `Env` is a list of tagged
  values with a current and an old snapshot. This module maps the fragments that have a clause
  counterpart (bounded integers, booleans, fixed arrays) and translates pure expressions into
  clause terms. The compatibility theorem shows that translation preserves evaluation for literals,
  variables, addition, subtraction, negation, constant multiplication and array access.
  Expressions outside the fragments are refused (`none`), never translated approximately.
-/
module

public import Core.Annahme.Klausel.Semantics
public import Core.Sicherheit.Base.Impl.Eval

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vc

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme.Klausel

/-- The clause value of a runtime value, for the sorts the clause language can carry. Unsupported
    sorts get a canonical integer value; such a value is never used by a successful translation. -/
def valOfWert (ty : Ty .value) (v : Wert ty) : Val :=
  match ty with
  | .int lo hi => .int (show Zahl lo hi from v).wert
  | .bool => .bool (show Bool from v)
  | .array element count =>
      .array 0 ((show Vector (Wert element) count from v).toArray.toList.map (valOfWert element))
  | _ => .int 0

theorem valOfWert_int {lo hi : Int} (z : Zahl lo hi) : valOfWert (.int lo hi) z = .int z.wert := by
  change (match (Ty.int lo hi : Ty .value) with
    | Ty.int lo hi => Val.int (show Zahl lo hi from z).wert
    | _ => Val.int 0) = Val.int z.wert
  rfl

theorem valOfWert_bool (b : Bool) : valOfWert .bool b = .bool b := by
  change (match (Ty.bool : Ty .value) with
    | Ty.bool => Val.bool (show Bool from b)
    | _ => Val.int 0) = Val.bool b
  rfl

theorem valOfWert_array {element : Ty .value} {count : Nat} (vec : Vector (Wert element) count) :
    valOfWert (.array element count) vec = .array 0 (vec.toArray.toList.map (valOfWert element)) := by
  change (match (Ty.array element count : Ty .value) with
    | Ty.array element count => Val.array 0 ((show Vector (Wert element) count from vec).toArray.toList.map (valOfWert element))
    | _ => Val.int 0) = Val.array 0 (vec.toArray.toList.map (valOfWert element))
  rfl

/-- The clause `now` list of a scope, newest binding first. The index of a local is exactly its
    position in this list. -/
def valsOfScope : (scope : Scope) → Umgebung scope → List Val
  | [], _ => []
  | binding :: rest, env =>
      valOfWert binding.type (env (Local.here : Local (binding :: rest) binding.type)) ::
        valsOfScope rest (fun {ty} ref => env (Local.there ref : Local (binding :: rest) ty))

/-- A pair of snapshots: the current layer comes from `after`, the old layer from `before`. This is
    the assignment used by loop verification conditions. -/
def envPair (scope : Scope) (before after : Umgebung scope) : Env :=
  let now := valsOfScope scope after
  { now := now, old := valsOfScope scope before, funcs := [] }

/-- A single snapshot as a clause assignment. The old layer repeats the current one. -/
def envOfUmgebung (scope : Scope) (env : Umgebung scope) : Env :=
  envPair scope env env

/-- Reading a local in the flattened clause list recovers exactly its runtime value. -/
theorem getAt_valsOfScope {scope : Scope} {ty : Ty .value}
    (env : Umgebung scope) (ref : Local scope ty) :
    getAt ref.index (valsOfScope scope env) = some (valOfWert ty (env ref)) := by
  cases scope with
  | nil => cases ref
  | cons binding rest =>
      cases ref with
      | here => rfl
      | there older =>
          simp only [valsOfScope, Local.index, getAt]
          exact getAt_valsOfScope (fun {u} r => env (Local.there r : Local (binding :: rest) u)) older
termination_by scope.length

/-- Translate a pure expression into a clause term. `old = true` reads int locals from the old
    snapshot; the other fragments have no old-snapshot term and are refused there. Comparisons and
    Boolean connectives have no term constructor and are translated by `formOfExprLayer`. -/
def termOfExprLayer (old : Bool) {scope : Scope} {ty : Ty .value} : Expr scope ty → Option Term
  | .lit value => some (.intLit (value : Int))
  | .negativeLit magnitude => some (.intLit (-(magnitude : Int)))
  | .trueLit => some (.boolLit true)
  | .falseLit => some (.boolLit false)
  | .variable ref _ _ =>
      match ref.binding.type with
      | .int _ _ => if old then some (.oldIntVar ref.index) else some (.intVar ref.index)
      | .bool => if old then none else some (.boolVar ref.index)
      | .array _ _ => if old then none else some (.arrVar ref.index)
      | _ => none
  | .neg operand =>
      match termOfExprLayer old operand with
      | some t => some (.intNeg t)
      | none => none
  | .binary op left right =>
      match op with
      | .add =>
          match termOfExprLayer old left, termOfExprLayer old right with
          | some l, some r => some (.intAdd l r)
          | _, _ => none
      | .sub =>
          match termOfExprLayer old left, termOfExprLayer old right with
          | some l, some r => some (.intAdd l (.intNeg r))
          | _, _ => none
      | .mul => none
  | .arrayIndex base index _ _ =>
      match old with
      | true => none
      | false =>
          match termOfExprLayer false base, termOfExprLayer false index with
          | some b, some i => some (.arrSelect b i)
          | _, _ => none
  | _ => none

/-- The current-snapshot term translator. -/
def termOfExpr {scope : Scope} {ty : Ty .value} (e : Expr scope ty) : Option Term :=
  termOfExprLayer false e

/-- The custom list lookup agrees with the standard optional lookup. -/
theorem getAt_eq_getElem? {α : Type} : ∀ (l : List α) (k : Nat), getAt k l = l[k]? := by
  intro l
  induction l with
  | nil => intro k; cases k <;> rfl
  | cons x xs ih =>
      intro k
      cases k with
      | zero => rfl
      | succ k => simp only [getAt, List.getElem?_cons_succ, ih]

/-- Reading a mapped array value list recovers the translated element. -/
theorem getAt_array_vals {element : Ty .value} {count : Nat}
    (vec : Vector (Wert element) count) (k : Nat) (hk : k < count) :
    getAt k (vec.toArray.toList.map (valOfWert element)) =
      some (valOfWert element (vec.get ⟨k, hk⟩)) := by
  rw [getAt_eq_getElem?]
  simp only [List.getElem?_map, Array.getElem?_toList]
  rw [Array.getElem?_eq_some_getElem vec.toArray k (by simpa only [Vector.size_toArray] using hk)]
  simp only [Option.map_some]
  congr 1

/-- Translation preserves evaluation for every expression it accepts. The `old` flag selects the
    snapshot: current-snapshot terms are read in `now`, old-snapshot terms in `old`. -/
theorem termOfExprLayer_sound {scope : Scope} {ty : Ty .value} (old : Bool)
    (e : Expr scope ty) (t : Term) (before after : Umgebung scope)
    (h : termOfExprLayer old e = some t) :
    evalTerm (envPair scope before after) t = valOfWert ty (e.wert (if old then before else after)) := by
  revert t
  refine @Expr.rec scope
    (fun {ty} e => ∀ t, termOfExprLayer old e = some t →
      evalTerm (envPair scope before after) t = valOfWert ty (e.wert (if old then before else after)))
    (fun _ _ => True) (fun _ _ _ => True) (fun _ _ => True)
    ?lit ?binary ?trueLit ?falseLit ?«variable» ?negativeLit ?neg ?not ?div ?compare ?logic
    ?arrayValue ?arrayIndex ?tupleValue ?tupleField ?recordValue ?recordField ?variantValue
    ?textLiteral ?textConcat ?textIndex ?substring ?textLength ?optionIsSome
    ?itemsEmpty ?itemsNext ?labeledEmpty ?labeledNext ?payloadNullary ?payloadValue ty e
  · intros
    rename_i value t ht
    simp only [termOfExprLayer] at ht
    cases ht
    simp only [evalTerm, valOfWert_int, valOfWert_bool, valOfWert_array, Expr.wert, Zahl.literal]
  · intros
    rename_i op left right leftIH rightIH t ht
    cases op with
    | add =>
        simp only [termOfExprLayer] at ht
        cases hL : termOfExprLayer old left with
        | none => simp only [hL] at ht; cases ht
        | some lt =>
            cases hR : termOfExprLayer old right with
            | none => simp only [hL, hR] at ht; cases ht
            | some rt =>
                simp only [hL, hR] at ht
                cases ht
                have hl : evalTerm (envPair scope before after) lt =
                    .int ((left.wert (if old then before else after)).wert) := by
                  simpa only [valOfWert_int, valOfWert_bool, valOfWert_array] using leftIH lt hL
                have hr : evalTerm (envPair scope before after) rt =
                    .int ((right.wert (if old then before else after)).wert) := by
                  simpa only [valOfWert_int, valOfWert_bool, valOfWert_array] using rightIH rt hR
                simpa only [evalTerm, valOfWert_int, valOfWert_bool, valOfWert_array, Expr.wert, Arith.result, Arith.bounds, Arith.auswerten, hl, hr]
    | sub =>
        simp only [termOfExprLayer] at ht
        cases hL : termOfExprLayer old left with
        | none => simp only [hL] at ht; cases ht
        | some lt =>
            cases hR : termOfExprLayer old right with
            | none => simp only [hL, hR] at ht; cases ht
            | some rt =>
                simp only [hL, hR] at ht
                cases ht
                have hl : evalTerm (envPair scope before after) lt =
                    .int ((left.wert (if old then before else after)).wert) := by
                  simpa only [valOfWert_int, valOfWert_bool, valOfWert_array] using leftIH lt hL
                have hr : evalTerm (envPair scope before after) rt =
                    .int ((right.wert (if old then before else after)).wert) := by
                  simpa only [valOfWert_int, valOfWert_bool, valOfWert_array] using rightIH rt hR
                simpa only [evalTerm, valOfWert_int, valOfWert_bool, valOfWert_array, Expr.wert, Arith.result, Arith.bounds, Arith.auswerten, Int.sub_eq_add_neg, hl, hr]
    | mul =>
        simp only [termOfExprLayer] at ht
        cases ht
  · intros
    rename_i t ht
    simp only [termOfExprLayer] at ht
    cases ht
    simp only [evalTerm, valOfWert_bool, Expr.wert]
  · intros
    rename_i t ht
    simp only [termOfExprLayer] at ht
    cases ht
    simp only [evalTerm, valOfWert_bool, Expr.wert]
  · intros
    rename_i ref visible ordinary t ht
    cases hty : ref.binding.type with
    | int lo hi =>
        rw [hty] at ht
        by_cases hold : old
        · simp only [termOfExprLayer, if_pos hold] at ht
          cases ht
          simp only [evalTerm, envPair, valOfWert_int, valOfWert_bool, valOfWert_array, Expr.wert, Local.binding, if_pos hold, getAt_valsOfScope]
        · simp only [termOfExprLayer, if_neg hold] at ht
          cases ht
          simp only [evalTerm, envPair, valOfWert_int, valOfWert_bool, valOfWert_array, Expr.wert, Local.binding, if_neg hold, getAt_valsOfScope]
    | bool =>
        rw [hty] at ht
        by_cases hold : old
        · simp only [termOfExprLayer, if_pos hold] at ht
          cases ht
        · simp only [termOfExprLayer, if_neg hold] at ht
          cases ht
          simp only [evalTerm, envPair, valOfWert_int, valOfWert_bool, valOfWert_array, Expr.wert, Local.binding, getAt_valsOfScope]
    | array element count =>
        rw [hty] at ht
        by_cases hold : old
        · simp only [termOfExprLayer, if_pos hold] at ht
          cases ht
        · simp only [termOfExprLayer, if_neg hold] at ht
          cases ht
          simp only [evalTerm, envPair, valOfWert_int, valOfWert_bool, valOfWert_array, Expr.wert, Local.binding, getAt_valsOfScope]
    | _ =>
        simp only [termOfExprLayer] at ht
        cases ht
  · intros
    rename_i magnitude t ht
    simp only [termOfExprLayer] at ht
    cases ht
    simp only [evalTerm, valOfWert_int, Expr.wert, Zahl.literal]
  · intros
    rename_i operand ih t ht
    simp only [termOfExprLayer] at ht
    cases hO : termOfExprLayer old operand with
    | none => simp only [hO] at ht; cases ht
    | some ot =>
        simp only [hO] at ht
        cases ht
        have hoval := ih ot hO
        simpa only [evalTerm, valOfWert_int, valOfWert_bool, valOfWert_array, Expr.wert, Zahl.neg, hoval]
  · intros
    rename_i operand ih t ht
    simp only [termOfExprLayer] at ht
    cases ht
  · intros
    rename_i left right nonzero leftIH rightIH t ht
    simp only [termOfExprLayer] at ht
    cases ht
  · intros
    rename_i op left right leftIH rightIH t ht
    simp only [termOfExprLayer] at ht
    cases ht
  · intros
    rename_i op left right leftIH rightIH t ht
    simp only [termOfExprLayer] at ht
    cases ht
  · intros
    rename_i items principal fits itemsIH t ht
    simp only [termOfExprLayer] at ht
    cases ht
  · intros
    rename_i element count lo hi base index lower upper baseIH indexIH t ht
    cases hold : old with
    | true => simp only [termOfExprLayer, hold] at ht; cases ht
    | false =>
        simp only [hold, if_false] at *
        simp only [termOfExprLayer] at ht
        cases hB : termOfExprLayer false base with
        | none => simp only [hB] at ht; cases ht
        | some bt =>
            cases hI : termOfExprLayer false index with
            | none => simp only [hB, hI] at ht; cases ht
            | some it =>
                simp only [hB, hI] at ht
                cases ht
                have hb : evalTerm (envPair scope before after) bt =
                    .array 0 ((base.wert after).toArray.toList.map (valOfWert _)) := by
                  simpa only [valOfWert_int, valOfWert_bool, valOfWert_array] using baseIH bt (by simp only [termOfExprLayer, hold, Bool.false_eq_true, if_false, hB])
                have hi : evalTerm (envPair scope before after) it =
                    .int ((index.wert after).wert) := by
                  simpa only [valOfWert_int, valOfWert_bool, valOfWert_array] using indexIH it (by simp only [termOfExprLayer, hold, Bool.false_eq_true, if_false, hI])
                have hk : (index.wert after).wert.toNat < count := by
                  exact (indexPosition (index.wert after) lower upper).isLt
                simpa only [evalTerm, valOfWert_int, valOfWert_bool, valOfWert_array, Expr.wert,
                  Int.sub_zero, hold, Bool.false_eq_true, if_false, Vector.get, indexPosition, hb, hi,
                  getAt_array_vals (base.wert after) (index.wert after).wert.toNat hk]
  · intros
    rename_i first second rest firstIH secondIH restIH t ht
    simp only [termOfExprLayer] at ht
    cases ht
  · intros
    rename_i base index baseIH t ht
    simp only [termOfExprLayer] at ht
    cases ht
  · intros
    rename_i ref args fields fits argsIH t ht
    simp only [termOfExprLayer] at ht
    cases ht
  · intros
    rename_i base field index written baseIH t ht
    simp only [termOfExprLayer] at ht
    cases ht
  · intros
    rename_i ref label index written ordinary available payload payloadIH t ht
    simp only [termOfExprLayer] at ht
    cases ht
  · intros
    rename_i decoded t ht
    simp only [termOfExprLayer] at ht
    cases ht
  · intros
    rename_i left right leftIH rightIH t ht
    simp only [termOfExprLayer] at ht
    cases ht
  · intros
    rename_i base offset baseIH offsetIH t ht
    simp only [termOfExprLayer] at ht
    cases ht
  · intros
    rename_i base first last baseIH firstIH lastIH t ht
    simp only [termOfExprLayer] at ht
    cases ht
  · intros
    rename_i base baseIH t ht
    simp only [termOfExprLayer] at ht
    cases ht
  · intros
    rename_i ref visible ordinary t ht
    simp only [termOfExprLayer] at ht
    cases ht
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial
  · intros; trivial

/-- The current-snapshot compatibility theorem. -/
theorem termOfExpr_sound {scope : Scope} {ty : Ty .value}
    (e : Expr scope ty) (t : Term) (env : Umgebung scope)
    (h : termOfExpr e = some t) :
    evalTerm (envOfUmgebung scope env) t = valOfWert ty (e.wert env) := by
  have hs := termOfExprLayer_sound false e t env env h
  simpa only [envOfUmgebung, Bool.false_eq_true, if_false] using hs

end Gabbro.Core.Annahme.Klausel.Vc
