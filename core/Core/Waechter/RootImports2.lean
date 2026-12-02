/-
  File:      Core/Waechter/RootImports2.lean
  Subject:   The second block of package-root imports, moved out of `Core.lean` to keep it below the
             file size limit. `Core.lean` imports this module publicly; the import set is unchanged.
-/
module
public import Core.Ast.Declaration.FutureOwnership
public import Core.Ast.Declaration.FutureOwnershipPaths
