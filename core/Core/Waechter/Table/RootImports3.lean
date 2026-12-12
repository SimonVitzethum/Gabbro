/-
  File:      Core/Waechter/Table/RootImports3.lean
  Subject:   The third block of package-root imports, moved out of `Core.lean` in their original order to keep it
             below the file size limit. `Core.lean` imports this module publicly at the position of the block.
-/
module
public import Core.Assumption.Clause.Syntax
public import Core.Assumption.Clause.Domain
public import Core.Assumption.Clause.Semantics
public import Core.Assumption.Clause.Decision
public import Core.Assumption.Clause.Coverage
public import Core.Assumption.Clause.Statements
public import Core.Assumption.Clause.Fragments
public import Core.Katalog.Gleit
public import Core.Ast.TextValue.PrintLiteral
public import Core.Ast.TextValue.Bytes
public import Core.Ast.Inventory.Open
