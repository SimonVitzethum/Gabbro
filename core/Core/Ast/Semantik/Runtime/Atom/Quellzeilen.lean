module

public import Core.Ast.Semantik.Runtime.Atom.Pegel
public import Core.Ast.Semantik.Runtime.ExpressionCode

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Beobachtung

def Fragment.lokalePegelBei (p : Fragment) (pc : Nat) : List Bool :=
  let eingang := p.eingang.map Binding.secret
  if pc = p.code.length then p.ausgangPegel.getD eingang else
    match p.lokalePegel.find? (fun (start, stop, _) => start ≤ pc && pc < stop) with
    | some (_, _, row) => row
    | none => eingang

def Fragment.hatGeheimeLokale (p : Fragment) : Bool :=
  p.eingang.any Binding.secret ||
    (p.lokalePegel.any (fun (_, _, row) => row.any id) ||
      (p.ausgangPegel.getD []).any id)

def quellEtikett (secret : Bool) : Beobachtung.Etikett :=
  (if secret then Beobachtung.Pegel.geheim else Beobachtung.Pegel.offen).zuEtikett

def Fragment.endpunktEtikett (p : Fragment) (e : Katalog.Endpunkt) : Etikett :=
  quellEtikett (p.geheimeEndpunkte.contains e)

def Fragment.quellBeschriftung (p : Fragment) : Beschriftung where
  lokal pc slot := quellEtikett (((p.lokalePegelBei pc)[slot]?).getD false)

/-- Local observations use the declaration row at the frame's program counter. -/
def Fragment.flussdaten (p : Fragment) : Beobachtung.Flussdaten Befehl Rahmen Zelle Int :=
  { ausgaben := Rahmen.ausgaben
    lokal := fun _ => ⟨1, fun _ => ∅, fun r _ =>
      if p.hatGeheimeLokale then r.sicht p.quellBeschriftung else r⟩ }

end Gabbro.Core.Ast.Semantik
