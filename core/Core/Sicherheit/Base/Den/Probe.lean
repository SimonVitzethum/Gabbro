module

public import Core.Sicherheit.Base.Den.Eval

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

abbrev immutableSubject {result : Option (Ty .value)} {before : Scope}
    (name : Identifier) (ordinary : name.val ≠ "mut".toList) (value : Expr before ty)
    (env : DenEnv before) : DenSubject := DenSubject.core (.letImmutable name ordinary value) env

abbrev tupleSubject {result : Option (Ty .value)} {before : Scope} (pattern : TuplePattern)
    (annotation : Option WrittenType)
    (checked : pattern.valid before annotation (first :: second :: types))
    (value : Expr before (tupleType (first :: second :: types))) (env : DenEnv before) : DenSubject :=
  DenSubject.core (.letTuple pattern annotation checked value) env

/-- Probe: a concrete core form compared to a second derivation after generalising its scope. -/
theorem probeLetImmutable {functions : List BFunction}
    {before : Scope} (name : Identifier) (ordinary : name.val ≠ "mut".toList)
    (value : Expr before ty) (env : DenEnv before)
    {o₁ o₂ : Outcome (immutableSubject name ordinary value env).result
        (immutableSubject name ordinary value env).scope}
    (h₁ : Den functions (immutableSubject name ordinary value env) o₁)
    (h₂ : Den functions (immutableSubject name ordinary value env) o₂) : o₁ = o₂ := by
  generalize hb : (immutableSubject name ordinary value env).scope = s at *
  cases h₁
  cases h₂
  rfl

/-- Probe: the same for a computed-scope tuple binder. -/
theorem probeLetTuple {functions : List BFunction}
    {before : Scope} (pattern : TuplePattern) (annotation : Option WrittenType)
    (checked : pattern.valid before annotation (first :: second :: types))
    (value : Expr before (tupleType (first :: second :: types))) (env : DenEnv before)
    {o₁ o₂ : Outcome (tupleSubject pattern annotation checked value env).result
        (tupleSubject pattern annotation checked value env).scope}
    (h₁ : Den functions (tupleSubject pattern annotation checked value env) o₁)
    (h₂ : Den functions (tupleSubject pattern annotation checked value env) o₂) : o₁ = o₂ := by
  generalize hb : (tupleSubject pattern annotation checked value env).scope = s at *
  cases h₁
  cases h₂
  rfl

end Gabbro.Core.Base.Den

end
