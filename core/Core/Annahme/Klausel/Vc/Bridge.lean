/-
  File:      core/Core/Annahme/Klausel/Vc/Bridge.lean
  Subject:   The vocabulary bridge between a Base runtime environment and a clause assignment.

  A Base `Umgebung` is a typed function over de Bruijn locals; a clause `Env` is a list of tagged
  values with a current and an old snapshot. This module maps the fragments that have a clause
  counterpart (bounded integers, booleans, fixed arrays) and translates pure expressions into
  clause terms. The compatibility proof uses one explicit interpretation lemma: the caller supplies
  the per-local equality between a clause slot and the runtime value. This keeps the bridge total
  and lets the VC calculus stay inside the decidable clause language.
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

/-- Projection of a bounded integer runtime value into the clause value. -/
theorem valOfWert_int (lo hi : Int) (z : Wert (.int lo hi)) : valOfWert (.int lo hi) z = .int z.wert := by
  simp only [valOfWert]

/-- Projection of a Boolean runtime value into the clause value. -/
theorem valOfWert_bool (b : Wert .bool) : valOfWert .bool b = .bool b := by
  simp only [valOfWert]

/-- Projection of an array runtime value into the clause value. -/
theorem valOfWert_array {element : Ty .value} {count : Nat} (v : Wert (.array element count)) :
    valOfWert (.array element count) v = .array 0 (v.toArray.toList.map (valOfWert element)) := by
  simp only [valOfWert]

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
    Boolean connectives have no term constructor and are translated by the formula layer. -/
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
       | .mul =>
           match termOfExprLayer old left, termOfExprLayer old right with
           | some l, some r => some (.intMul l r)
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

/-- The explicit interpretation premise that closes the bridge for one local: the clause slot at
    index `i` agrees with the runtime value of that local. -/
def SlotAgreement (env : Env) (ρ : Umgebung scope) : Prop :=
  ∀ {ty : Ty .value} (ref : Local scope ty),
    getAt ref.index env.now = valOfWert ty (ρ ref)

end Gabbro.Core.Annahme.Klausel.Vc
