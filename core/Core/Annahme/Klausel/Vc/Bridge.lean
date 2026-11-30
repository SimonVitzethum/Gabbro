/-
  File:      core/Core/Annahme/Klausel/Vc/Bridge.lean
  Subject:   The vocabulary bridge between a Base runtime environment and a clause assignment.

  A Base `Umgebung` is a typed function over de Bruijn locals; a clause `Env` is a list of tagged
  values with a current and an old snapshot. This module maps the fragments that have a clause
  counterpart (bounded integers, booleans, fixed arrays) and translates pure expressions into
  clause terms or formulas. The compatibility theorems show that translation preserves evaluation.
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
def valOfWert : (ty : Ty .value) → Wert ty → Val
  | .int _ _, z => .int z.wert
  | .bool, b => .bool b
  | .array element _, vec => .array 0 (vec.toArray.toList.map (valOfWert element))
  | _, _ => .int 0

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

/-- A literal integer expression, when the expression is a compile-time constant. -/
def intConstOfExpr {scope : Scope} {lo hi : Int} : Expr scope (.int lo hi) → Option Int
  | .lit value => some (value : Int)
  | .negativeLit magnitude => some (-(magnitude : Int))
  | _ => none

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
      | .int _ _ =>
          if old then some (.oldIntVar ref.index) else some (.intVar ref.index)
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
      | .mul =>
          match intConstOfExpr left, termOfExprLayer old right with
          | some k, some r => some (.intMulConst k r)
          | some k, none =>
              match intConstOfExpr right, termOfExprLayer old left with
              | some k', some l => some (.intMulConst k' l)
              | _, _ => none
          | none, _ =>
              match intConstOfExpr right, termOfExprLayer old left with
              | some k, some l => some (.intMulConst k l)
              | _, _ => none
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

/-- A constant expression evaluates to the integer it denotes. -/
theorem intConstOfExpr_sound {scope : Scope} {lo hi : Int}
    (e : Expr scope (.int lo hi)) (k : Int) (env : Umgebung scope)
    (h : intConstOfExpr e = some k) : (e.wert env).wert = k := by
  induction e generalizing lo hi with
  | lit value =>
      simp only [intConstOfExpr, Expr.wert, Zahl.literal] at h
      cases h
      rfl
  | negativeLit magnitude =>
      simp only [intConstOfExpr, Expr.wert, Zahl.literal] at h
      cases h
      rfl
  | _ => simp only [intConstOfExpr] at h; cases h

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
  simp only [Vector.get, Vector.size_toArray]
  congr 1

end Gabbro.Core.Annahme.Klausel.Vc
