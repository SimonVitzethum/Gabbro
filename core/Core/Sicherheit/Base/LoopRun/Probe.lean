module
public import Core.Sicherheit.Base.Syntax
public import Core.Sicherheit.Base.Impl.Step

open Gabbro.Core.Ast

namespace Gabbro.Core.Base.Impl

def probeVariantDepth {result : Option (Ty .value)} {scope : Scope}
    {labels : List Identifier} {payloads : List (Option (Ty .value))} {allow : Bool}
    (arms : Gabbro.Core.Base.BVariantArms result scope allow labels payloads) : Nat :=
  match arms with
  | .done => 0
  | .nullary _ _ _ rest => probeVariantDepth rest + 1
  | .payload _ _ _ _ rest => probeVariantDepth rest + 1
  | .wildcard _ _ _ => 0

end Gabbro.Core.Base.Impl
