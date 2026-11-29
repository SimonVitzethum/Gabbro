module

public import Core.Ast.Semantik.Runtime.Befehl

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

theorem testPure (r : Rahmen) : (pure r : Id Rahmen).fortsetzungen = r.fortsetzungen := by
  rfl

theorem testSpringe (d : Nat) (r : Rahmen) (live : Nat → Bool) :
    ((Befehl.springe d).auswerten r live).fortsetzungen = r.fortsetzungen := by
  rfl

theorem testWenn (slot : Nat) (bit : Bool) (d : Nat) (r : Rahmen) (live : Nat → Bool) :
    ((Befehl.springeWenn slot bit d).auswerten r live).zaehler = r.zaehler := by
  rfl

theorem testVariante (source : Nat) (name : List Char) (labels : List Identifier)
    (cases : List (Option (Ty .value))) (branches : List (Nat × Bool))
    (r : Rahmen) (live : Nat → Bool) :
    ((Befehl.waehleVariante source name labels cases branches).auswerten r live).fortsetzungen =
      r.fortsetzungen := by
  cases h : (r.temp source).bind (wertAls (variantValueType name labels cases)) with
  | none => simp only [Befehl.auswerten, h, Id.run, testPure]; rfl
  | some value =>
      cases g : branches[(variantCase cases value).1]? with
      | none => simp only [Befehl.auswerten, h, g, Id.run, testPure]; rfl
      | some pair => simp only [Befehl.auswerten, h, g, Id.run, testPure]; rfl

end Gabbro.Core.Beobachtung
