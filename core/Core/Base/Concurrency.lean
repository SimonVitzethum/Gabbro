module

public import Core.Base.Registry
public import Core.Ast.Tree.Root

@[expose] public section

namespace Gabbro.Core.Base

open Gabbro.Core.Ast

/-- The structured concurrency constructs. A lock is a checked handle, a wait is only ever on a
    declared condition, and a child runs a structured body rather than an instruction address. -/
inductive BConcurrency (Body : Option (Ty .value) → Scope → Type)
    (result : Option (Ty .value)) : Scope → Scope → Type where
  /-- Acquire a checked lock handle at its declared rank (`SperrAktion.nehmen`). -/
  | lockAcquire (lock : Local scope ty) (visible : lock.visible) :
      BConcurrency Body result scope scope
  /-- Release a held lock handle (`SperrAktion.geben`). -/
  | lockRelease (lock : Local scope ty) (visible : lock.visible) :
      BConcurrency Body result scope scope
  /-- Wait on a declared condition while holding its condition lock (`Aktion.warte`). -/
  | waitCondition (condition : Expr scope .bool) (lock : Local scope ty)
      (visible : lock.visible) : BConcurrency Body result scope scope
  /-- Start a child context running a structured body (`Fadenform.starte`). -/
  | spawn (name : Identifier) (ordinary : ordinaryLocal name) (argument : Expr scope ty)
      (body : Body result scope) : BConcurrency Body result scope scope
  /-- Join a child context and bind its result at a written type (`Fadenform.verbinde`). -/
  | join (child : Local scope ty) (visible : child.visible) (name : Identifier)
      (ordinary : ordinaryLocal name) (written : WrittenType) (valid : written.valid scope) :
      BConcurrency Body result scope (written.binding name false false :: scope)

namespace BConcurrency

/-- The register name of a concurrency construct. -/
def entryName : BConcurrency Body result before after → BName
  | .lockAcquire .. => .lockAcquire
  | .lockRelease .. => .lockRelease
  | .waitCondition .. => .waitCondition
  | .spawn .. => .spawn
  | .join .. => .join

end BConcurrency

end Gabbro.Core.Base
