module

public import Core.Ast.Semantik.Runtime.Atom.Quelljournal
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

/-- Resolve a projection at the final instruction position of a composed fragment. -/
def Fragment.quellFreigabe (p : Fragment) (pc : Nat) : Option (Nat × ReleaseDekl) :=
  let row := ((p.freigaben.find? (fun entry => entry.1 == pc)).map Prod.snd).bind
    (quellFreigabeDeklaration pc)
  row.filter fun (channel, r) => (p.code[pc]?).any fun
    | .release actual _ secret lo hi =>
      decide (channel = actual ∧ r.quelle = quellEtikett secret ∧ r.projektion.eingang = (lo, hi))
    | _ => false

/-- Only rows validated at their source position can publish release events. -/
def Fragment.journalEntry (p : Fragment) : Ausgabe Int → Bool
  | .wert .. => true
  | .freigabe site label value =>
    (p.quellFreigabe site).any (fun (_, row) => decide (label = row.quelle) && (row.projektion.auswerten value).isSome)

def Befehl.istFreigabe : Befehl → Bool
  | .release .. => true
  | _ => false

/-- The authorized comparison of already published journal entries. -/
def Fragment.freigabeDaten (p : Fragment) (site : Nat) : Option (Freigabe Int) :=
  (p.quellFreigabe site).map fun (channel, row) => row.freigabe channel

def Fragment.journalSicht (p : Fragment) : Ausgabe Int → Ausgabe Int :=
  Ausgabe.projizieren p.freigabeDaten

/-- The projection available at the current release cut, if its typed operand is present. -/
def Fragment.freigabeJetzt (p : Fragment) (r : Rahmen) : Option (Ausgabe Int) := do
  let .release _ source _ lo hi ← p.code[r.pc]? | none
  let (_, row) ← p.quellFreigabe r.pc
  let raw ← r.releaseValue source lo hi
  let value ← row.projektion.auswerten raw
  some (.freigabe r.pc row.quelle value)

/-- The public frame records the authorized result at this cut and in past releases. -/
def Fragment.freigabeSicht (p : Fragment) (r : Rahmen) : List (Ausgabe Int) :=
  (p.freigabeJetzt r).getD (.wert 0 0) :: (r.ausgaben.filter p.journalEntry).map p.journalSicht

def Fragment.rahmenSicht (p : Fragment) (β : Beschriftung) (r : Rahmen) : Rahmen :=
  { r.sicht β with
    ausgaben := if p.code.any Befehl.istFreigabe then p.freigabeSicht r else r.ausgaben }

theorem Fragment.rahmenSicht_ohneFreigabe (p : Fragment) (β : Beschriftung) (r : Rahmen)
    (noRelease : p.code.any Befehl.istFreigabe = false) :
    p.rahmenSicht β r = r.sicht β := by
  simp only [Fragment.rahmenSicht, noRelease, Bool.false_eq_true, if_false, Rahmen.sicht]

/-- Local observations use the declaration row at the frame's program counter. -/
def Fragment.flussdaten (p : Fragment) : Beobachtung.Flussdaten Befehl Rahmen Zelle Int :=
  { ausgaben := fun r => r.ausgaben.filter p.journalEntry
    freigabe := p.freigabeDaten
    lokal := fun _ => ⟨1, fun _ => ∅, fun r _ =>
      if p.hatGeheimeLokale then p.rahmenSicht p.quellBeschriftung r else r⟩ }

end Gabbro.Core.Ast.Semantik
