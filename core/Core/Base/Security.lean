module

public import Core.Base.Registry
public import Core.Ast.Tree.Root
public import Core.Sicherheit.Ref.Machine

@[expose] public section

namespace Gabbro.Core.Base

open Gabbro.Core.Ast

/-- The safety constructs. The end-of-life erasure of a high value is its own construct rather
    than a clause of scope exit, so the checker can decide it at the exact last use. -/
inductive BSecurity (result : Option (Ty .value)) : Scope → Scope → Type where
  /-- Create a key cell and bind its checked handle (`Ref.Kind.key`). -/
  | keyCreate (name : Identifier) (ordinary : ordinaryLocal name) (written : WrittenType)
      (valid : written.valid scope) :
      BSecurity result scope (written.binding name false false :: scope)
  /-- Create a nonce cell and bind its checked handle (`Ref.Kind.nonce`). -/
  | nonceCreate (name : Identifier) (ordinary : ordinaryLocal name) (written : WrittenType)
      (valid : written.valid scope) :
      BSecurity result scope (written.binding name false false :: scope)
  /-- Wrap data under a key and an optional single-use nonce (`Ref.Step.crypto`). -/
  | wrap (name : Identifier) (ordinary : ordinaryLocal name) (key : Local scope ty)
      (visible : key.visible) (nonce : Option (Local scope ty))
      (payload : Expr scope source) (written : WrittenType) (valid : written.valid scope) :
      BSecurity result scope (written.binding name false false :: scope)
  /-- Extend the measurement log with the written value (`ExecForm.measure`). -/
  | measure (target : Expr scope (.int lo hi)) : BSecurity result scope scope
  /-- Produce an attestation quote over the measurement log (`ExecForm.attest`). -/
  | attest (name : Identifier) (ordinary : ordinaryLocal name) (written : WrittenType)
      (valid : written.valid scope) :
      BSecurity result scope (written.binding name false false :: scope)
  /-- Overwrite a high value at its last live use so no trace remains after free
      (`Ref.Properties.erasureAt`). -/
  | eraseHigh (value : Local scope ty) (visible : value.visible)
      (high : value.binding.secret = true) : BSecurity result scope scope

namespace BSecurity

/-- The register name of a safety construct. -/
def entryName : BSecurity result before after → BName
  | .keyCreate .. => .keyCreate
  | .nonceCreate .. => .nonceCreate
  | .wrap .. => .wrap
  | .measure .. => .measure
  | .attest .. => .attest
  | .eraseHigh .. => .eraseHigh

end BSecurity

end Gabbro.Core.Base
