/-
  File:      Core.lean
  Subject:   The package root of the new Gabbro model (`dokumente/PERFECT-MODEL.md`). Every module of `core/` is
             reached from here; `core/` never imports `grammatik/`.
-/
module
public import Core.Waechter.RootImports
public import Core.Waechter.RootImports2
meta import Core.Waechter.Check

#check_core
