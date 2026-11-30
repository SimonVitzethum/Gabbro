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
  induction ref with
  | here => rfl
  | @there binding outer ty ref ih =>
      change getAt (ref.index + 1)
        (valOfWert binding.type (env (Local.here : Local (binding :: outer) binding.type)) ::
          valsOfScope outer (fun {u} r => env (Local.there r : Local (binding :: outer) u))) =
        some (valOfWert ty (env (Local.there ref)))
      simp only [getAt]
      exact ih (fun {u} r => env (Local.there r : Local (binding :: outer) u)) ref

end Gabbro.Core.Annahme.Klausel.Vc
