/-
  File:      Core/Waechter/RootImports.lean
  Subject:   The first block of package-root imports, moved out of `Core.lean` to keep it below the
             file size limit. `Core.lean` imports this module publicly; the import set is unchanged.
-/
module
public import Core.Text.Model
public import Core.Annahme.DomaeneBeweise.Unentscheidbar
