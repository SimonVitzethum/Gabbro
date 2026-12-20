module

public import Core.Trusted.Decl.Ast

@[expose] public section

namespace Gabbro.Core.Ref

/-- The parse relation of the framework: a word list parses to a form when the dispatch reads it so.
    Each surface constructor that enters adds its rule here as the parse function gains its arm; the
    skeleton forms are already all present, so the relation is total on their word lists. -/
def ParseStmt (words : List (List Char)) (s : Stmt) : Prop :=
  parseLineWords words = some s

end Gabbro.Core.Ref
