/-
  File:      Core/Waechter/Table/RootImports3.lean
  Subject:   The third block of package-root imports, moved out of `Core.lean` in their original order to keep it
             below the file size limit. `Core.lean` imports this module publicly at the position of the block.
-/
module
public import Core.Annahme.Klausel.Syntax
public import Core.Annahme.Klausel.Domain
public import Core.Annahme.Klausel.Semantics
public import Core.Annahme.Klausel.Decision
public import Core.Annahme.Klausel.Coverage
public import Core.Annahme.Klausel.Aussagen
public import Core.Annahme.Klausel.Fragments
public import Core.Katalog.Gleit
public import Core.Ast.TextValue.PrintLiteral
public import Core.Ast.TextValue.Bytes
public import Core.Ast.Inventory.Offen
