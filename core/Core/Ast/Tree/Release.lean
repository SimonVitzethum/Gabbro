module

public import Core.Ast.Tree.Root

@[expose] public section

namespace Gabbro.Core.Ast

/-- The projection's only input is the value submitted at the release site. -/
def releaseProjektionsScope (name : Identifier) (lo hi : Int) : Scope :=
  [⟨name, .int lo hi, false, false, true⟩]

/-- A written integer projection elaborates to a pure expression over its input. -/
structure ReleaseProjektion where
  name : Identifier
  ordinary : ordinaryLocal name
  eingang : Int × Int
  ausgang : Int × Int
  rumpf : Expr (releaseProjektionsScope name eingang.1 eingang.2) (.int ausgang.1 ausgang.2)

end Gabbro.Core.Ast
