module

public import Core.Ast.Semantik.Runtime.Regeln
public import Core.Ast.Semantik.Runtime.Frame
public import Core.Ast.Semantik.Runtime.Klasse.Klasse
public import Core.Ast.Semantik.Elaborierung
public import Core.Beobachtung.Schranken

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Wirkung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

/-- A frame belongs to a call of `f` when `f` runs on it or waits in its stack.
    This is the generic notion of "step `t` belongs to the call of `f`" used by
    every effect-clause statement: the frame stack of the acting context at the
    cut together with the head command `kopf s c`. -/
def Aktiv (frame : Rahmen) (f : Identifier) : Prop :=
  frame.funktion = some f ∨ ∃ k ∈ frame.fortsetzungen, k.funktion = some f

/-- Tick data of context `c` belongs to a call of `f` executing `b`: the frame
    of `c` is active for `f` and the head command at the cut is `b`. -/
def GehoertZu (code : List Befehl) (s : Zustand) (c : Kontext) (f : Identifier)
    (b : Befehl) : Prop :=
  Aktiv (s.lokal c) f ∧ kopf code s c = some b

theorem gehoertZu_kopf {code : List Befehl} {s : Zustand} {c : Kontext}
    {f : Identifier} {b : Befehl} (h : GehoertZu code s c f b) :
    kopf code s c = some b :=
  h.2

theorem gehoertZu_aktiv {code : List Befehl} {s : Zustand} {c : Kontext}
    {f : Identifier} {b : Befehl} (h : GehoertZu code s c f b) :
    Aktiv (s.lokal c) f :=
  h.1

/-- The head command is always taken from the code: `kopf` reads `code[pc]?`.
    Every checker-to-run proof goes through this fact. -/
theorem kopf_mem {code : List Befehl} {s : Zustand} {c : Kontext} {b : Befehl}
    (h : kopf code s c = some b) : b ∈ code := by
  simp only [kopf] at h
  cases hs : s.status c with
  | ruht => simp only [hs] at h
  | laeuft =>
      simp only [hs] at h
      cases hr : (s.lokal c).rueckgabe with
      | some _ => simp only [hr] at h
      | none =>
          simp only [hr] at h
          cases hstop : (s.lokal c).stopp.isNone with
          | false => simp only [hstop, Bool.false_eq_true, if_false] at h
          | true =>
              simp only [hstop, if_true] at h
              exact List.mem_of_getElem? h
  | beendet _ => simp only [hs] at h

/-- The static function table parsed from flat code: name with body start and
    body length. Only `definiere` opens a body of `skip - 1` instructions; only
    `starte` followed by `ende` closes the top level. Anything else is refused,
    so checker-passing code has exactly the elaborated layout. -/
def defDaten : Befehl → Option (Identifier × Nat)
  | .definiere name _ _ _ _ skip _ _ _ => some (name, skip)
  | _ => none

/-- A start instruction. -/
def istStarte : Befehl → Bool
  | .starte _ => true
  | _ => false

theorem istStarte_ist {b : Befehl} (h : istStarte b = true) :
    ∃ n, b = .starte n := by
  cases b with
  | starte n => exact ⟨n, rfl⟩
  | literal _ _ => by rw [show istStarte (Befehl.literal _ _) = false from rfl] at h; cases h
  | binaer _ _ => by rw [show istStarte (Befehl.binaer _ _) = false from rfl] at h; cases h
  | binden _ _ => by rw [show istStarte (Befehl.binden _ _) = false from rfl] at h; cases h
  | wahrheitswert _ _ => by rw [show istStarte (Befehl.wahrheitswert _ _) = false from rfl] at h; cases h
  | lesen _ _ => by rw [show istStarte (Befehl.lesen _ _) = false from rfl] at h; cases h
  | negativ _ _ => by rw [show istStarte (Befehl.negativ _ _) = false from rfl] at h; cases h
  | negieren _ => by rw [show istStarte (Befehl.negieren _) = false from rfl] at h; cases h
  | verneinen _ => by rw [show istStarte (Befehl.verneinen _) = false from rfl] at h; cases h
  | teilen _ => by rw [show istStarte (Befehl.teilen _) = false from rfl] at h; cases h
  | vergleichen _ _ => by rw [show istStarte (Befehl.vergleichen _ _) = false from rfl] at h; cases h
  | springeWenn _ _ _ => by rw [show istStarte (Befehl.springeWenn _ _ _) = false from rfl] at h; cases h
  | zuweisen _ _ _ => by rw [show istStarte (Befehl.zuweisen _ _ _) = false from rfl] at h; cases h
  | zurueck _ _ => by rw [show istStarte (Befehl.zurueck _ _) = false from rfl] at h; cases h
  | springe _ => by rw [show istStarte (Befehl.springe _) = false from rfl] at h; cases h
  | blockEnde _ => by rw [show istStarte (Befehl.blockEnde _) = false from rfl] at h; cases h
  | bindeWert _ _ _ => by rw [show istStarte (Befehl.bindeWert _ _ _) = false from rfl] at h; cases h
  | definiere _ _ _ _ _ _ _ _ => by rw [show istStarte (Befehl.definiere _ _ _ _ _ _ _ _) = false from rfl] at h; cases h
  | rufe _ _ _ => by rw [show istStarte (Befehl.rufe _ _ _) = false from rfl] at h; cases h
  | rueckVoid => by rw [show istStarte (Befehl.rueckVoid) = false from rfl] at h; cases h
  | pruefeMass _ => by rw [show istStarte (Befehl.pruefeMass _) = false from rfl] at h; cases h
  | setzePasszahl _ _ => by rw [show istStarte (Befehl.setzePasszahl _ _) = false from rfl] at h; cases h
  | whileTest _ _ _ => by rw [show istStarte (Befehl.whileTest _ _ _) = false from rfl] at h; cases h
  | forAnfang _ _ _ _ _ => by rw [show istStarte (Befehl.forAnfang _ _ _ _ _) = false from rfl] at h; cases h
  | forTest _ _ => by rw [show istStarte (Befehl.forTest _ _) = false from rfl] at h; cases h
  | forNaechster _ _ => by rw [show istStarte (Befehl.forNaechster _ _) = false from rfl] at h; cases h
  | zurueckSprung _ => by rw [show istStarte (Befehl.zurueckSprung _) = false from rfl] at h; cases h
  | ende => by rw [show istStarte (Befehl.ende) = false from rfl] at h; cases h
  | baueArray _ _ _ => by rw [show istStarte (Befehl.baueArray _ _ _) = false from rfl] at h; cases h
  | liesArray _ _ _ => by rw [show istStarte (Befehl.liesArray _ _ _) = false from rfl] at h; cases h
  | baueTupel _ _ => by rw [show istStarte (Befehl.baueTupel _ _) = false from rfl] at h; cases h
  | liesTupelfeld _ _ _ => by rw [show istStarte (Befehl.liesTupelfeld _ _ _) = false from rfl] at h; cases h
  | bindeTupel _ _ _ => by rw [show istStarte (Befehl.bindeTupel _ _ _) = false from rfl] at h; cases h
  | definiereRecord _ _ _ => by rw [show istStarte (Befehl.definiereRecord _ _ _) = false from rfl] at h; cases h
  | baueRecord _ _ _ _ _ => by rw [show istStarte (Befehl.baueRecord _ _ _ _ _) = false from rfl] at h; cases h
  | liesRecordFeld _ _ _ _ _ => by rw [show istStarte (Befehl.liesRecordFeld _ _ _ _ _) = false from rfl] at h; cases h
  | setzeRecordFeld _ _ _ _ _ _ => by rw [show istStarte (Befehl.setzeRecordFeld _ _ _ _ _ _) = false from rfl] at h; cases h
  | definiereVariante _ _ _ => by rw [show istStarte (Befehl.definiereVariante _ _ _) = false from rfl] at h; cases h
  | baueVariante _ _ _ _ _ => by rw [show istStarte (Befehl.baueVariante _ _ _ _ _) = false from rfl] at h; cases h
  | waehleVariante _ _ _ _ _ => by rw [show istStarte (Befehl.waehleVariante _ _ _ _ _) = false from rfl] at h; cases h
  | textLiteral _ _ => by rw [show istStarte (Befehl.textLiteral _ _) = false from rfl] at h; cases h
  | textConcat _ _ _ => by rw [show istStarte (Befehl.textConcat _ _ _) = false from rfl] at h; cases h
  | textIndex _ _ => by rw [show istStarte (Befehl.textIndex _ _) = false from rfl] at h; cases h
  | substring _ _ => by rw [show istStarte (Befehl.substring _ _) = false from rfl] at h; cases h
  | textLength _ _ => by rw [show istStarte (Befehl.textLength _ _) = false from rfl] at h; cases h
  | definiereTraeger _ _ _ _ => by rw [show istStarte (Befehl.definiereTraeger _ _ _ _) = false from rfl] at h; cases h
  | optionIstBesetzt _ _ => by rw [show istStarte (Befehl.optionIstBesetzt _ _) = false from rfl] at h; cases h
  | definiereEffektgruppe _ => by rw [show istStarte (Befehl.definiereEffektgruppe _) = false from rfl] at h; cases h
  | waehleUmgebung _ _ _ => by rw [show istStarte (Befehl.waehleUmgebung _ _ _) = false from rfl] at h; cases h
  | bindeRegion _ _ => by rw [show istStarte (Befehl.bindeRegion _ _) = false from rfl] at h; cases h
  | zugriff _ => by rw [show istStarte (Befehl.zugriff _) = false from rfl] at h; cases h
  | faden _ => by rw [show istStarte (Befehl.faden _) = false from rfl] at h; cases h
  | aussen _ => by rw [show istStarte (Befehl.aussen _) = false from rfl] at h; cases h
  | maskiere _ _ => by rw [show istStarte (Befehl.maskiere _ _) = false from rfl] at h; cases h
  | prioritaet _ => by rw [show istStarte (Befehl.prioritaet _) = false from rfl] at h; cases h
  | sendeUnterbrechung _ _ => by rw [show istStarte (Befehl.sendeUnterbrechung _ _) = false from rfl] at h; cases h
  | leiteLeitung _ _ _ => by rw [show istStarte (Befehl.leiteLeitung _ _ _) = false from rfl] at h; cases h
  | emit _ _ => by rw [show istStarte (Befehl.emit _ _) = false from rfl] at h; cases h
  | release _ _ _ _ _ => by rw [show istStarte (Befehl.release _ _ _ _ _) = false from rfl] at h; cases h

theorem defDaten_ist {b : Befehl} {name : Identifier} {skip : Nat}
    (h : defDaten b = some (name, skip)) :
    ∃ params result globale misstAbstieg ruft effects,
      b = .definiere name params result globale skip misstAbstieg ruft effects := by
  cases b with
  | definiere ps r g gl sk m ru ef =>
      cases Option.some.inj h
      exact ⟨_, _, _, _, _, _, rfl⟩
  | literal _ _ => by rw [show defDaten (Befehl.literal _ _) = none from rfl] at h; cases h
  | binaer _ _ => by rw [show defDaten (Befehl.binaer _ _) = none from rfl] at h; cases h
  | binden _ _ => by rw [show defDaten (Befehl.binden _ _) = none from rfl] at h; cases h
  | wahrheitswert _ _ => by rw [show defDaten (Befehl.wahrheitswert _ _) = none from rfl] at h; cases h
  | lesen _ _ => by rw [show defDaten (Befehl.lesen _ _) = none from rfl] at h; cases h
  | negativ _ _ => by rw [show defDaten (Befehl.negativ _ _) = none from rfl] at h; cases h
  | negieren _ => by rw [show defDaten (Befehl.negieren _) = none from rfl] at h; cases h
  | verneinen _ => by rw [show defDaten (Befehl.verneinen _) = none from rfl] at h; cases h
  | teilen _ => by rw [show defDaten (Befehl.teilen _) = none from rfl] at h; cases h
  | vergleichen _ _ => by rw [show defDaten (Befehl.vergleichen _ _) = none from rfl] at h; cases h
  | springeWenn _ _ _ => by rw [show defDaten (Befehl.springeWenn _ _ _) = none from rfl] at h; cases h
  | zuweisen _ _ _ => by rw [show defDaten (Befehl.zuweisen _ _ _) = none from rfl] at h; cases h
  | zurueck _ _ => by rw [show defDaten (Befehl.zurueck _ _) = none from rfl] at h; cases h
  | springe _ => by rw [show defDaten (Befehl.springe _) = none from rfl] at h; cases h
  | blockEnde _ => by rw [show defDaten (Befehl.blockEnde _) = none from rfl] at h; cases h
  | bindeWert _ _ _ => by rw [show defDaten (Befehl.bindeWert _ _ _) = none from rfl] at h; cases h
  | rufe _ _ _ => by rw [show defDaten (Befehl.rufe _ _ _) = none from rfl] at h; cases h
  | rueckVoid => by rw [show defDaten (Befehl.rueckVoid) = none from rfl] at h; cases h
  | pruefeMass _ => by rw [show defDaten (Befehl.pruefeMass _) = none from rfl] at h; cases h
  | setzePasszahl _ _ => by rw [show defDaten (Befehl.setzePasszahl _ _) = none from rfl] at h; cases h
  | whileTest _ _ _ => by rw [show defDaten (Befehl.whileTest _ _ _) = none from rfl] at h; cases h
  | forAnfang _ _ _ _ _ => by rw [show defDaten (Befehl.forAnfang _ _ _ _ _) = none from rfl] at h; cases h
  | forTest _ _ => by rw [show defDaten (Befehl.forTest _ _) = none from rfl] at h; cases h
  | forNaechster _ _ => by rw [show defDaten (Befehl.forNaechster _ _) = none from rfl] at h; cases h
  | zurueckSprung _ => by rw [show defDaten (Befehl.zurueckSprung _) = none from rfl] at h; cases h
  | starte _ => by rw [show defDaten (Befehl.starte _) = none from rfl] at h; cases h
  | ende => by rw [show defDaten (Befehl.ende) = none from rfl] at h; cases h
  | baueArray _ _ _ => by rw [show defDaten (Befehl.baueArray _ _ _) = none from rfl] at h; cases h
  | liesArray _ _ _ => by rw [show defDaten (Befehl.liesArray _ _ _) = none from rfl] at h; cases h
  | baueTupel _ _ => by rw [show defDaten (Befehl.baueTupel _ _) = none from rfl] at h; cases h
  | liesTupelfeld _ _ _ => by rw [show defDaten (Befehl.liesTupelfeld _ _ _) = none from rfl] at h; cases h
  | bindeTupel _ _ _ => by rw [show defDaten (Befehl.bindeTupel _ _ _) = none from rfl] at h; cases h
  | definiereRecord _ _ _ => by rw [show defDaten (Befehl.definiereRecord _ _ _) = none from rfl] at h; cases h
  | baueRecord _ _ _ _ _ => by rw [show defDaten (Befehl.baueRecord _ _ _ _ _) = none from rfl] at h; cases h
  | liesRecordFeld _ _ _ _ _ => by rw [show defDaten (Befehl.liesRecordFeld _ _ _ _ _) = none from rfl] at h; cases h
  | setzeRecordFeld _ _ _ _ _ _ => by rw [show defDaten (Befehl.setzeRecordFeld _ _ _ _ _ _) = none from rfl] at h; cases h
  | definiereVariante _ _ _ => by rw [show defDaten (Befehl.definiereVariante _ _ _) = none from rfl] at h; cases h
  | baueVariante _ _ _ _ _ => by rw [show defDaten (Befehl.baueVariante _ _ _ _ _) = none from rfl] at h; cases h
  | waehleVariante _ _ _ _ _ => by rw [show defDaten (Befehl.waehleVariante _ _ _ _ _) = none from rfl] at h; cases h
  | textLiteral _ _ => by rw [show defDaten (Befehl.textLiteral _ _) = none from rfl] at h; cases h
  | textConcat _ _ _ => by rw [show defDaten (Befehl.textConcat _ _ _) = none from rfl] at h; cases h
  | textIndex _ _ => by rw [show defDaten (Befehl.textIndex _ _) = none from rfl] at h; cases h
  | substring _ _ => by rw [show defDaten (Befehl.substring _ _) = none from rfl] at h; cases h
  | textLength _ _ => by rw [show defDaten (Befehl.textLength _ _) = none from rfl] at h; cases h
  | definiereTraeger _ _ _ _ => by rw [show defDaten (Befehl.definiereTraeger _ _ _ _) = none from rfl] at h; cases h
  | optionIstBesetzt _ _ => by rw [show defDaten (Befehl.optionIstBesetzt _ _) = none from rfl] at h; cases h
  | definiereEffektgruppe _ => by rw [show defDaten (Befehl.definiereEffektgruppe _) = none from rfl] at h; cases h
  | waehleUmgebung _ _ _ => by rw [show defDaten (Befehl.waehleUmgebung _ _ _) = none from rfl] at h; cases h
  | bindeRegion _ _ => by rw [show defDaten (Befehl.bindeRegion _ _) = none from rfl] at h; cases h
  | zugriff _ => by rw [show defDaten (Befehl.zugriff _) = none from rfl] at h; cases h
  | faden _ => by rw [show defDaten (Befehl.faden _) = none from rfl] at h; cases h
  | aussen _ => by rw [show defDaten (Befehl.aussen _) = none from rfl] at h; cases h
  | maskiere _ _ => by rw [show defDaten (Befehl.maskiere _ _) = none from rfl] at h; cases h
  | prioritaet _ => by rw [show defDaten (Befehl.prioritaet _) = none from rfl] at h; cases h
  | sendeUnterbrechung _ _ => by rw [show defDaten (Befehl.sendeUnterbrechung _ _) = none from rfl] at h; cases h
  | leiteLeitung _ _ _ => by rw [show defDaten (Befehl.leiteLeitung _ _ _) = none from rfl] at h; cases h
  | emit _ _ => by rw [show defDaten (Befehl.emit _ _) = none from rfl] at h; cases h
  | release _ _ _ _ _ => by rw [show defDaten (Befehl.release _ _ _ _ _) = none from rfl] at h; cases h

/-- An end instruction. -/
def istEnde : Befehl → Bool
  | .ende => true
  | _ => false

theorem istEnde_ist {b : Befehl} (h : istEnde b = true) : b = .ende := by
  cases b with
  | ende => rfl
  | literal _ _ => by rw [show istEnde (Befehl.literal _ _) = false from rfl] at h; cases h
  | binaer _ _ => by rw [show istEnde (Befehl.binaer _ _) = false from rfl] at h; cases h
  | binden _ _ => by rw [show istEnde (Befehl.binden _ _) = false from rfl] at h; cases h
  | wahrheitswert _ _ => by rw [show istEnde (Befehl.wahrheitswert _ _) = false from rfl] at h; cases h
  | lesen _ _ => by rw [show istEnde (Befehl.lesen _ _) = false from rfl] at h; cases h
  | negativ _ _ => by rw [show istEnde (Befehl.negativ _ _) = false from rfl] at h; cases h
  | negieren _ => by rw [show istEnde (Befehl.negieren _) = false from rfl] at h; cases h
  | verneinen _ => by rw [show istEnde (Befehl.verneinen _) = false from rfl] at h; cases h
  | teilen _ => by rw [show istEnde (Befehl.teilen _) = false from rfl] at h; cases h
  | vergleichen _ _ => by rw [show istEnde (Befehl.vergleichen _ _) = false from rfl] at h; cases h
  | springeWenn _ _ _ => by rw [show istEnde (Befehl.springeWenn _ _ _) = false from rfl] at h; cases h
  | zuweisen _ _ _ => by rw [show istEnde (Befehl.zuweisen _ _ _) = false from rfl] at h; cases h
  | zurueck _ _ => by rw [show istEnde (Befehl.zurueck _ _) = false from rfl] at h; cases h
  | springe _ => by rw [show istEnde (Befehl.springe _) = false from rfl] at h; cases h
  | blockEnde _ => by rw [show istEnde (Befehl.blockEnde _) = false from rfl] at h; cases h
  | bindeWert _ _ _ => by rw [show istEnde (Befehl.bindeWert _ _ _) = false from rfl] at h; cases h
  | definiere _ _ _ _ _ _ _ _ => by rw [show istEnde (Befehl.definiere _ _ _ _ _ _ _ _) = false from rfl] at h; cases h
  | rufe _ _ _ => by rw [show istEnde (Befehl.rufe _ _ _) = false from rfl] at h; cases h
  | rueckVoid => by rw [show istEnde (Befehl.rueckVoid) = false from rfl] at h; cases h
  | pruefeMass _ => by rw [show istEnde (Befehl.pruefeMass _) = false from rfl] at h; cases h
  | setzePasszahl _ _ => by rw [show istEnde (Befehl.setzePasszahl _ _) = false from rfl] at h; cases h
  | whileTest _ _ _ => by rw [show istEnde (Befehl.whileTest _ _ _) = false from rfl] at h; cases h
  | forAnfang _ _ _ _ _ => by rw [show istEnde (Befehl.forAnfang _ _ _ _ _) = false from rfl] at h; cases h
  | forTest _ _ => by rw [show istEnde (Befehl.forTest _ _) = false from rfl] at h; cases h
  | forNaechster _ _ => by rw [show istEnde (Befehl.forNaechster _ _) = false from rfl] at h; cases h
  | zurueckSprung _ => by rw [show istEnde (Befehl.zurueckSprung _) = false from rfl] at h; cases h
  | starte _ => by rw [show istEnde (Befehl.starte _) = false from rfl] at h; cases h
  | baueArray _ _ _ => by rw [show istEnde (Befehl.baueArray _ _ _) = false from rfl] at h; cases h
  | liesArray _ _ _ => by rw [show istEnde (Befehl.liesArray _ _ _) = false from rfl] at h; cases h
  | baueTupel _ _ => by rw [show istEnde (Befehl.baueTupel _ _) = false from rfl] at h; cases h
  | liesTupelfeld _ _ _ => by rw [show istEnde (Befehl.liesTupelfeld _ _ _) = false from rfl] at h; cases h
  | bindeTupel _ _ _ => by rw [show istEnde (Befehl.bindeTupel _ _ _) = false from rfl] at h; cases h
  | definiereRecord _ _ _ => by rw [show istEnde (Befehl.definiereRecord _ _ _) = false from rfl] at h; cases h
  | baueRecord _ _ _ _ _ => by rw [show istEnde (Befehl.baueRecord _ _ _ _ _) = false from rfl] at h; cases h
  | liesRecordFeld _ _ _ _ _ => by rw [show istEnde (Befehl.liesRecordFeld _ _ _ _ _) = false from rfl] at h; cases h
  | setzeRecordFeld _ _ _ _ _ _ => by rw [show istEnde (Befehl.setzeRecordFeld _ _ _ _ _ _) = false from rfl] at h; cases h
  | definiereVariante _ _ _ => by rw [show istEnde (Befehl.definiereVariante _ _ _) = false from rfl] at h; cases h
  | baueVariante _ _ _ _ _ => by rw [show istEnde (Befehl.baueVariante _ _ _ _ _) = false from rfl] at h; cases h
  | waehleVariante _ _ _ _ _ => by rw [show istEnde (Befehl.waehleVariante _ _ _ _ _) = false from rfl] at h; cases h
  | textLiteral _ _ => by rw [show istEnde (Befehl.textLiteral _ _) = false from rfl] at h; cases h
  | textConcat _ _ _ => by rw [show istEnde (Befehl.textConcat _ _ _) = false from rfl] at h; cases h
  | textIndex _ _ => by rw [show istEnde (Befehl.textIndex _ _) = false from rfl] at h; cases h
  | substring _ _ => by rw [show istEnde (Befehl.substring _ _) = false from rfl] at h; cases h
  | textLength _ _ => by rw [show istEnde (Befehl.textLength _ _) = false from rfl] at h; cases h
  | definiereTraeger _ _ _ _ => by rw [show istEnde (Befehl.definiereTraeger _ _ _ _) = false from rfl] at h; cases h
  | optionIstBesetzt _ _ => by rw [show istEnde (Befehl.optionIstBesetzt _ _) = false from rfl] at h; cases h
  | definiereEffektgruppe _ => by rw [show istEnde (Befehl.definiereEffektgruppe _) = false from rfl] at h; cases h
  | waehleUmgebung _ _ _ => by rw [show istEnde (Befehl.waehleUmgebung _ _ _) = false from rfl] at h; cases h
  | bindeRegion _ _ => by rw [show istEnde (Befehl.bindeRegion _ _) = false from rfl] at h; cases h
  | zugriff _ => by rw [show istEnde (Befehl.zugriff _) = false from rfl] at h; cases h
  | faden _ => by rw [show istEnde (Befehl.faden _) = false from rfl] at h; cases h
  | aussen _ => by rw [show istEnde (Befehl.aussen _) = false from rfl] at h; cases h
  | maskiere _ _ => by rw [show istEnde (Befehl.maskiere _ _) = false from rfl] at h; cases h
  | prioritaet _ => by rw [show istEnde (Befehl.prioritaet _) = false from rfl] at h; cases h
  | sendeUnterbrechung _ _ => by rw [show istEnde (Befehl.sendeUnterbrechung _ _) = false from rfl] at h; cases h
  | leiteLeitung _ _ _ => by rw [show istEnde (Befehl.leiteLeitung _ _ _) = false from rfl] at h; cases h
  | emit _ _ => by rw [show istEnde (Befehl.emit _ _) = false from rfl] at h; cases h
  | release _ _ _ _ _ => by rw [show istEnde (Befehl.release _ _ _ _ _) = false from rfl] at h; cases h

def parseStruktur : List Befehl → Nat → Nat → Option (List (Identifier × Nat × Nat))
  | code, pos, 0 =>
      if code[pos]? = none then some [] else none
  | code, pos, fuel + 1 =>
      match code[pos]? with
      | none => some []
      | some b =>
          match defDaten b with
          | some (name, skip) =>
              (parseStruktur code (pos + skip) fuel).map ((name, pos + 1, skip - 1) :: ·)
          | none =>
              if istStarte b then
                match code[pos + 1]? with
                | some b1 =>
                    if istEnde b1 then
                      if code[pos + 2]? = none then some [] else none
                    else none
                | _ => none
              else none

/-- The body slice of a parsed function, empty for unknown names. -/
def koerperVon (code : List Befehl) (name : Identifier) : List Befehl :=
  match (parseStruktur code 0 (code.length + 1)).bind
      (·.find? (fun e => decide (e.1.val = name.val))) with
  | none => []
  | some (_, start, len) => (code.drop start).take len

/-- The call targets named inside a body slice. -/
def rufZieleInstr : Befehl → List Identifier
  | .rufe name .. => [name]
  | _ => []

/-- Call sites of a body with their offsets, in order. -/
def rufStellenAux : List Befehl → Nat → List (Nat × Identifier)
  | [], _ => []
  | (.rufe name ..) :: rest, k => (k, name) :: rufStellenAux rest (k + 1)
  | _ :: rest, k => rufStellenAux rest (k + 1)

/-- Call sites of a body slice with their offsets, in order. -/
def rufStellen (body : List Befehl) : List (Nat × Identifier) :=
  rufStellenAux body 0

/-- The remaining static cost from offset `k`: the rest of the body plus the
    leaf costs of the call sites at or after `k`. -/
def restKosten (code : List Befehl) (f : Identifier) (k : Nat) : Nat :=
  let body := koerperVon code f
  let nach := (rufStellen body).filter fun s => decide (k ≤ s.1)
  (body.length - k) + ((nach.map fun s => (koerperVon code s.2).length).sum)

/-- Every non-entry body is call-free: only the entry function may call.
    Together with the next condition this leaves exactly one call level. -/
def blaetterRein (code : List Befehl) (haupt : Identifier) : Bool :=
  match parseStruktur code 0 (code.length + 1) with
  | none => false
  | some tab =>
      tab.all fun e =>
        decide (e.1.val = haupt.val) || (rufStellen (koerperVon code e.1)).isEmpty

/-- The entry function never calls itself. -/
def hauptNichtSelbst (code : List Befehl) (haupt : Identifier) : Bool :=
  !((((rufStellen (koerperVon code haupt)).map fun s => s.2.val).contains haupt.val))

/-- Every parsed body ends with a return instruction, so execution never
    falls through the end of a body into the next static region. -/
def endetMitRueckkehr (code : List Befehl) : Bool :=
  match parseStruktur code 0 (code.length + 1) with
  | none => false
  | some tab =>
      tab.all fun e =>
        match (koerperVon code e.1).reverse with
        | [] => false
        | last :: _ => istRueckkehr last

/-- Defined names are unique, so a definition executes only at its static
    position and registers its static address. -/
def eindeutigeNamen (code : List Befehl) : Bool :=
  match parseStruktur code 0 (code.length + 1) with
  | none => false
  | some tab => decide ((tab.map (fun e => e.1.val)).Nodup)

/-- The static one-level call cost of `haupt`: the remaining cost from offset
    zero. Every site executes at most once and every callee is a leaf. -/
def kostenEinfach (code : List Befehl) (haupt : Identifier) : Nat :=
  restKosten code haupt 0

/-- The entry target named by the first `starte` instruction, if any. -/
def starteZiel (code : List Befehl) : Option Identifier :=
  match code.find? (fun
    | .starte _ => true
    | _ => false) with
  | some (.starte name) => some name
  | _ => none

/-- Straight-line body instructions: exactly one program-counter step forward
    (`pc + 1`) or a call or a return, never a jump, a definition, a start or a
    stop. Every behavioural bound (cost, limit, exits) is proved over bodies
    built only from these. -/
def geradlinig : Befehl → Bool
  | .literal .. | .binaer .. | .wahrheitswert .. | .lesen .. | .negativ ..
  | .negieren .. | .verneinen .. | .teilen .. | .vergleichen ..
  | .binden .. | .zuweisen .. | .bindeWert .. | .blockEnde .. => true
  | .rueckVoid | .zurueck .. => true
  | .rufe .. => true
  | _ => false

/-- A return instruction: it pops the continuation stack. -/
def istRueckkehr : Befehl → Bool
  | .rueckVoid | .zurueck .. => true
  | _ => false

/-- A non-returning straight-line instruction advances `pc` by exactly one.
    By inspection of `Befehl.auswerten`: every listed arm ends in a record
    update with `pc + 1`; only `ruf` and `rueckkehr` differ. -/
theorem geradlinig_pc {b : Befehl} {frame : Rahmen} {live : Nat → Bool}
    (hlin : geradlinig b = true) (hret : istRueckkehr b = false)
    (hruf : ∀ name args bind, b ≠ .rufe name args bind) :
    (b.auswerten frame live).pc = frame.pc + 1 := by
  cases b with
  | literal _ _ => rfl
  | binaer _ _ => rfl
  | binden _ _ => rfl
  | wahrheitswert _ _ => rfl
  | lesen _ _ => rfl
  | negativ _ _ => rfl
  | negieren _ => rfl
  | verneinen _ => rfl
  | teilen _ => rfl
  | vergleichen _ _ => rfl
  | springeWenn _ _ _ => by rw [show geradlinig (Befehl.springeWenn _ _ _) = false from rfl] at hlin; cases hlin
  | zuweisen _ _ _ => rfl
  | zurueck _ _ => by rw [show istRueckkehr (Befehl.zurueck _ _) = true from rfl] at hret; cases hret
  | springe _ => by rw [show geradlinig (Befehl.springe _) = false from rfl] at hlin; cases hlin
  | blockEnde _ => rfl
  | bindeWert _ _ _ => rfl
  | definiere _ _ _ _ _ _ _ _ => by rw [show geradlinig (Befehl.definiere _ _ _ _ _ _ _ _) = false from rfl] at hlin; cases hlin
  | rufe name args bind => exact False.elim (hruf name args bind rfl)
  | rueckVoid => by rw [show istRueckkehr (Befehl.rueckVoid) = true from rfl] at hret; cases hret
  | pruefeMass _ => by rw [show geradlinig (Befehl.pruefeMass _) = false from rfl] at hlin; cases hlin
  | setzePasszahl _ _ => by rw [show geradlinig (Befehl.setzePasszahl _ _) = false from rfl] at hlin; cases hlin
  | whileTest _ _ _ => by rw [show geradlinig (Befehl.whileTest _ _ _) = false from rfl] at hlin; cases hlin
  | forAnfang _ _ _ _ _ => by rw [show geradlinig (Befehl.forAnfang _ _ _ _ _) = false from rfl] at hlin; cases hlin
  | forTest _ _ => by rw [show geradlinig (Befehl.forTest _ _) = false from rfl] at hlin; cases hlin
  | forNaechster _ _ => by rw [show geradlinig (Befehl.forNaechster _ _) = false from rfl] at hlin; cases hlin
  | zurueckSprung _ => by rw [show geradlinig (Befehl.zurueckSprung _) = false from rfl] at hlin; cases hlin
  | starte _ => by rw [show geradlinig (Befehl.starte _) = false from rfl] at hlin; cases hlin
  | ende => by rw [show geradlinig (Befehl.ende) = false from rfl] at hlin; cases hlin
  | baueArray _ _ _ => by rw [show geradlinig (Befehl.baueArray _ _ _) = false from rfl] at hlin; cases hlin
  | liesArray _ _ _ => by rw [show geradlinig (Befehl.liesArray _ _ _) = false from rfl] at hlin; cases hlin
  | baueTupel _ _ => by rw [show geradlinig (Befehl.baueTupel _ _) = false from rfl] at hlin; cases hlin
  | liesTupelfeld _ _ _ => by rw [show geradlinig (Befehl.liesTupelfeld _ _ _) = false from rfl] at hlin; cases hlin
  | bindeTupel _ _ _ => by rw [show geradlinig (Befehl.bindeTupel _ _ _) = false from rfl] at hlin; cases hlin
  | definiereRecord _ _ _ => by rw [show geradlinig (Befehl.definiereRecord _ _ _) = false from rfl] at hlin; cases hlin
  | baueRecord _ _ _ _ _ => by rw [show geradlinig (Befehl.baueRecord _ _ _ _ _) = false from rfl] at hlin; cases hlin
  | liesRecordFeld _ _ _ _ _ => by rw [show geradlinig (Befehl.liesRecordFeld _ _ _ _ _) = false from rfl] at hlin; cases hlin
  | setzeRecordFeld _ _ _ _ _ _ => by rw [show geradlinig (Befehl.setzeRecordFeld _ _ _ _ _ _) = false from rfl] at hlin; cases hlin
  | definiereVariante _ _ _ => by rw [show geradlinig (Befehl.definiereVariante _ _ _) = false from rfl] at hlin; cases hlin
  | baueVariante _ _ _ _ _ => by rw [show geradlinig (Befehl.baueVariante _ _ _ _ _) = false from rfl] at hlin; cases hlin
  | waehleVariante _ _ _ _ _ => by rw [show geradlinig (Befehl.waehleVariante _ _ _ _ _) = false from rfl] at hlin; cases hlin
  | textLiteral _ _ => by rw [show geradlinig (Befehl.textLiteral _ _) = false from rfl] at hlin; cases hlin
  | textConcat _ _ _ => by rw [show geradlinig (Befehl.textConcat _ _ _) = false from rfl] at hlin; cases hlin
  | textIndex _ _ => by rw [show geradlinig (Befehl.textIndex _ _) = false from rfl] at hlin; cases hlin
  | substring _ _ => by rw [show geradlinig (Befehl.substring _ _) = false from rfl] at hlin; cases hlin
  | textLength _ _ => by rw [show geradlinig (Befehl.textLength _ _) = false from rfl] at hlin; cases hlin
  | definiereTraeger _ _ _ _ => by rw [show geradlinig (Befehl.definiereTraeger _ _ _ _) = false from rfl] at hlin; cases hlin
  | optionIstBesetzt _ _ => by rw [show geradlinig (Befehl.optionIstBesetzt _ _) = false from rfl] at hlin; cases hlin
  | definiereEffektgruppe _ => by rw [show geradlinig (Befehl.definiereEffektgruppe _) = false from rfl] at hlin; cases hlin
  | waehleUmgebung _ _ _ => by rw [show geradlinig (Befehl.waehleUmgebung _ _ _) = false from rfl] at hlin; cases hlin
  | bindeRegion _ _ => by rw [show geradlinig (Befehl.bindeRegion _ _) = false from rfl] at hlin; cases hlin
  | zugriff _ => by rw [show geradlinig (Befehl.zugriff _) = false from rfl] at hlin; cases hlin
  | faden _ => by rw [show geradlinig (Befehl.faden _) = false from rfl] at hlin; cases hlin
  | aussen _ => by rw [show geradlinig (Befehl.aussen _) = false from rfl] at hlin; cases hlin
  | maskiere _ _ => by rw [show geradlinig (Befehl.maskiere _ _) = false from rfl] at hlin; cases hlin
  | prioritaet _ => by rw [show geradlinig (Befehl.prioritaet _) = false from rfl] at hlin; cases hlin
  | sendeUnterbrechung _ _ => by rw [show geradlinig (Befehl.sendeUnterbrechung _ _) = false from rfl] at hlin; cases hlin
  | leiteLeitung _ _ _ => by rw [show geradlinig (Befehl.leiteLeitung _ _ _) = false from rfl] at hlin; cases hlin
  | emit _ _ => by rw [show geradlinig (Befehl.emit _ _) = false from rfl] at hlin; cases hlin
  | release _ _ _ _ _ => by rw [show geradlinig (Befehl.release _ _ _ _ _) = false from rfl] at hlin; cases hlin

/-- A non-call straight-line instruction keeps the continuation stack:
    `schreibe` and the plain record updates never touch `fortsetzungen`. -/
theorem geradlinig_stapel {b : Befehl} {frame : Rahmen} {live : Nat → Bool}
    (hlin : geradlinig b = true)
    (hruf : ∀ name args bind, b ≠ .rufe name args bind)
    (hret : istRueckkehr b = false) :
    (b.auswerten frame live).fortsetzungen = frame.fortsetzungen := by
  cases b with
  | literal _ _ => rfl
  | binaer _ _ => rfl
  | binden _ _ => rfl
  | wahrheitswert _ _ => rfl
  | lesen _ _ => rfl
  | negativ _ _ => rfl
  | negieren _ => rfl
  | verneinen _ => rfl
  | teilen _ => rfl
  | vergleichen _ _ => rfl
  | springeWenn _ _ _ => by rw [show geradlinig (Befehl.springeWenn _ _ _) = false from rfl] at hlin; cases hlin
  | zuweisen _ _ _ => rfl
  | zurueck _ _ => by rw [show istRueckkehr (Befehl.zurueck _ _) = true from rfl] at hret; cases hret
  | springe _ => by rw [show geradlinig (Befehl.springe _) = false from rfl] at hlin; cases hlin
  | blockEnde _ => rfl
  | bindeWert _ _ _ => rfl
  | definiere _ _ _ _ _ _ _ _ => by rw [show geradlinig (Befehl.definiere _ _ _ _ _ _ _ _) = false from rfl] at hlin; cases hlin
  | rufe name args bind => exact False.elim (hruf name args bind rfl)
  | rueckVoid => by rw [show istRueckkehr (Befehl.rueckVoid) = true from rfl] at hret; cases hret
  | pruefeMass _ => by rw [show geradlinig (Befehl.pruefeMass _) = false from rfl] at hlin; cases hlin
  | setzePasszahl _ _ => by rw [show geradlinig (Befehl.setzePasszahl _ _) = false from rfl] at hlin; cases hlin
  | whileTest _ _ _ => by rw [show geradlinig (Befehl.whileTest _ _ _) = false from rfl] at hlin; cases hlin
  | forAnfang _ _ _ _ _ => by rw [show geradlinig (Befehl.forAnfang _ _ _ _ _) = false from rfl] at hlin; cases hlin
  | forTest _ _ => by rw [show geradlinig (Befehl.forTest _ _) = false from rfl] at hlin; cases hlin
  | forNaechster _ _ => by rw [show geradlinig (Befehl.forNaechster _ _) = false from rfl] at hlin; cases hlin
  | zurueckSprung _ => by rw [show geradlinig (Befehl.zurueckSprung _) = false from rfl] at hlin; cases hlin
  | starte _ => by rw [show geradlinig (Befehl.starte _) = false from rfl] at hlin; cases hlin
  | ende => by rw [show geradlinig (Befehl.ende) = false from rfl] at hlin; cases hlin
  | baueArray _ _ _ => by rw [show geradlinig (Befehl.baueArray _ _ _) = false from rfl] at hlin; cases hlin
  | liesArray _ _ _ => by rw [show geradlinig (Befehl.liesArray _ _ _) = false from rfl] at hlin; cases hlin
  | baueTupel _ _ => by rw [show geradlinig (Befehl.baueTupel _ _) = false from rfl] at hlin; cases hlin
  | liesTupelfeld _ _ _ => by rw [show geradlinig (Befehl.liesTupelfeld _ _ _) = false from rfl] at hlin; cases hlin
  | bindeTupel _ _ _ => by rw [show geradlinig (Befehl.bindeTupel _ _ _) = false from rfl] at hlin; cases hlin
  | definiereRecord _ _ _ => by rw [show geradlinig (Befehl.definiereRecord _ _ _) = false from rfl] at hlin; cases hlin
  | baueRecord _ _ _ _ _ => by rw [show geradlinig (Befehl.baueRecord _ _ _ _ _) = false from rfl] at hlin; cases hlin
  | liesRecordFeld _ _ _ _ _ => by rw [show geradlinig (Befehl.liesRecordFeld _ _ _ _ _) = false from rfl] at hlin; cases hlin
  | setzeRecordFeld _ _ _ _ _ _ => by rw [show geradlinig (Befehl.setzeRecordFeld _ _ _ _ _ _) = false from rfl] at hlin; cases hlin
  | definiereVariante _ _ _ => by rw [show geradlinig (Befehl.definiereVariante _ _ _) = false from rfl] at hlin; cases hlin
  | baueVariante _ _ _ _ _ => by rw [show geradlinig (Befehl.baueVariante _ _ _ _ _) = false from rfl] at hlin; cases hlin
  | waehleVariante _ _ _ _ _ => by rw [show geradlinig (Befehl.waehleVariante _ _ _ _ _) = false from rfl] at hlin; cases hlin
  | textLiteral _ _ => by rw [show geradlinig (Befehl.textLiteral _ _) = false from rfl] at hlin; cases hlin
  | textConcat _ _ _ => by rw [show geradlinig (Befehl.textConcat _ _ _) = false from rfl] at hlin; cases hlin
  | textIndex _ _ => by rw [show geradlinig (Befehl.textIndex _ _) = false from rfl] at hlin; cases hlin
  | substring _ _ => by rw [show geradlinig (Befehl.substring _ _) = false from rfl] at hlin; cases hlin
  | textLength _ _ => by rw [show geradlinig (Befehl.textLength _ _) = false from rfl] at hlin; cases hlin
  | definiereTraeger _ _ _ _ => by rw [show geradlinig (Befehl.definiereTraeger _ _ _ _) = false from rfl] at hlin; cases hlin
  | optionIstBesetzt _ _ => by rw [show geradlinig (Befehl.optionIstBesetzt _ _) = false from rfl] at hlin; cases hlin
  | definiereEffektgruppe _ => by rw [show geradlinig (Befehl.definiereEffektgruppe _) = false from rfl] at hlin; cases hlin
  | waehleUmgebung _ _ _ => by rw [show geradlinig (Befehl.waehleUmgebung _ _ _) = false from rfl] at hlin; cases hlin
  | bindeRegion _ _ => by rw [show geradlinig (Befehl.bindeRegion _ _) = false from rfl] at hlin; cases hlin
  | zugriff _ => by rw [show geradlinig (Befehl.zugriff _) = false from rfl] at hlin; cases hlin
  | faden _ => by rw [show geradlinig (Befehl.faden _) = false from rfl] at hlin; cases hlin
  | aussen _ => by rw [show geradlinig (Befehl.aussen _) = false from rfl] at hlin; cases hlin
  | maskiere _ _ => by rw [show geradlinig (Befehl.maskiere _ _) = false from rfl] at hlin; cases hlin
  | prioritaet _ => by rw [show geradlinig (Befehl.prioritaet _) = false from rfl] at hlin; cases hlin
  | sendeUnterbrechung _ _ => by rw [show geradlinig (Befehl.sendeUnterbrechung _ _) = false from rfl] at hlin; cases hlin
  | leiteLeitung _ _ _ => by rw [show geradlinig (Befehl.leiteLeitung _ _ _) = false from rfl] at hlin; cases hlin
  | emit _ _ => by rw [show geradlinig (Befehl.emit _ _) = false from rfl] at hlin; cases hlin
  | release _ _ _ _ _ => by rw [show geradlinig (Befehl.release _ _ _ _ _) = false from rfl] at hlin; cases hlin

/-- A non-call straight-line instruction keeps the running function. -/
theorem geradlinig_funktion {b : Befehl} {frame : Rahmen} {live : Nat → Bool}
    (hlin : geradlinig b = true)
    (hruf : ∀ name args bind, b ≠ .rufe name args bind)
    (hret : istRueckkehr b = false) :
    (b.auswerten frame live).funktion = frame.funktion := by
  cases b with
  | literal _ _ => rfl
  | binaer _ _ => rfl
  | binden _ _ => rfl
  | wahrheitswert _ _ => rfl
  | lesen _ _ => rfl
  | negativ _ _ => rfl
  | negieren _ => rfl
  | verneinen _ => rfl
  | teilen _ => rfl
  | vergleichen _ _ => rfl
  | springeWenn _ _ _ => by rw [show geradlinig (Befehl.springeWenn _ _ _) = false from rfl] at hlin; cases hlin
  | zuweisen _ _ _ => rfl
  | zurueck _ _ => by rw [show istRueckkehr (Befehl.zurueck _ _) = true from rfl] at hret; cases hret
  | springe _ => by rw [show geradlinig (Befehl.springe _) = false from rfl] at hlin; cases hlin
  | blockEnde _ => rfl
  | bindeWert _ _ _ => rfl
  | definiere _ _ _ _ _ _ _ _ => by rw [show geradlinig (Befehl.definiere _ _ _ _ _ _ _ _) = false from rfl] at hlin; cases hlin
  | rufe name args bind => exact False.elim (hruf name args bind rfl)
  | rueckVoid => by rw [show istRueckkehr (Befehl.rueckVoid) = true from rfl] at hret; cases hret
  | pruefeMass _ => by rw [show geradlinig (Befehl.pruefeMass _) = false from rfl] at hlin; cases hlin
  | setzePasszahl _ _ => by rw [show geradlinig (Befehl.setzePasszahl _ _) = false from rfl] at hlin; cases hlin
  | whileTest _ _ _ => by rw [show geradlinig (Befehl.whileTest _ _ _) = false from rfl] at hlin; cases hlin
  | forAnfang _ _ _ _ _ => by rw [show geradlinig (Befehl.forAnfang _ _ _ _ _) = false from rfl] at hlin; cases hlin
  | forTest _ _ => by rw [show geradlinig (Befehl.forTest _ _) = false from rfl] at hlin; cases hlin
  | forNaechster _ _ => by rw [show geradlinig (Befehl.forNaechster _ _) = false from rfl] at hlin; cases hlin
  | zurueckSprung _ => by rw [show geradlinig (Befehl.zurueckSprung _) = false from rfl] at hlin; cases hlin
  | starte _ => by rw [show geradlinig (Befehl.starte _) = false from rfl] at hlin; cases hlin
  | ende => by rw [show geradlinig (Befehl.ende) = false from rfl] at hlin; cases hlin
  | baueArray _ _ _ => by rw [show geradlinig (Befehl.baueArray _ _ _) = false from rfl] at hlin; cases hlin
  | liesArray _ _ _ => by rw [show geradlinig (Befehl.liesArray _ _ _) = false from rfl] at hlin; cases hlin
  | baueTupel _ _ => by rw [show geradlinig (Befehl.baueTupel _ _) = false from rfl] at hlin; cases hlin
  | liesTupelfeld _ _ _ => by rw [show geradlinig (Befehl.liesTupelfeld _ _ _) = false from rfl] at hlin; cases hlin
  | bindeTupel _ _ _ => by rw [show geradlinig (Befehl.bindeTupel _ _ _) = false from rfl] at hlin; cases hlin
  | definiereRecord _ _ _ => by rw [show geradlinig (Befehl.definiereRecord _ _ _) = false from rfl] at hlin; cases hlin
  | baueRecord _ _ _ _ _ => by rw [show geradlinig (Befehl.baueRecord _ _ _ _ _) = false from rfl] at hlin; cases hlin
  | liesRecordFeld _ _ _ _ _ => by rw [show geradlinig (Befehl.liesRecordFeld _ _ _ _ _) = false from rfl] at hlin; cases hlin
  | setzeRecordFeld _ _ _ _ _ _ => by rw [show geradlinig (Befehl.setzeRecordFeld _ _ _ _ _ _) = false from rfl] at hlin; cases hlin
  | definiereVariante _ _ _ => by rw [show geradlinig (Befehl.definiereVariante _ _ _) = false from rfl] at hlin; cases hlin
  | baueVariante _ _ _ _ _ => by rw [show geradlinig (Befehl.baueVariante _ _ _ _ _) = false from rfl] at hlin; cases hlin
  | waehleVariante _ _ _ _ _ => by rw [show geradlinig (Befehl.waehleVariante _ _ _ _ _) = false from rfl] at hlin; cases hlin
  | textLiteral _ _ => by rw [show geradlinig (Befehl.textLiteral _ _) = false from rfl] at hlin; cases hlin
  | textConcat _ _ _ => by rw [show geradlinig (Befehl.textConcat _ _ _) = false from rfl] at hlin; cases hlin
  | textIndex _ _ => by rw [show geradlinig (Befehl.textIndex _ _) = false from rfl] at hlin; cases hlin
  | substring _ _ => by rw [show geradlinig (Befehl.substring _ _) = false from rfl] at hlin; cases hlin
  | textLength _ _ => by rw [show geradlinig (Befehl.textLength _ _) = false from rfl] at hlin; cases hlin
  | definiereTraeger _ _ _ _ => by rw [show geradlinig (Befehl.definiereTraeger _ _ _ _) = false from rfl] at hlin; cases hlin
  | optionIstBesetzt _ _ => by rw [show geradlinig (Befehl.optionIstBesetzt _ _) = false from rfl] at hlin; cases hlin
  | definiereEffektgruppe _ => by rw [show geradlinig (Befehl.definiereEffektgruppe _) = false from rfl] at hlin; cases hlin
  | waehleUmgebung _ _ _ => by rw [show geradlinig (Befehl.waehleUmgebung _ _ _) = false from rfl] at hlin; cases hlin
  | bindeRegion _ _ => by rw [show geradlinig (Befehl.bindeRegion _ _) = false from rfl] at hlin; cases hlin
  | zugriff _ => by rw [show geradlinig (Befehl.zugriff _) = false from rfl] at hlin; cases hlin
  | faden _ => by rw [show geradlinig (Befehl.faden _) = false from rfl] at hlin; cases hlin
  | aussen _ => by rw [show geradlinig (Befehl.aussen _) = false from rfl] at hlin; cases hlin
  | maskiere _ _ => by rw [show geradlinig (Befehl.maskiere _ _) = false from rfl] at hlin; cases hlin
  | prioritaet _ => by rw [show geradlinig (Befehl.prioritaet _) = false from rfl] at hlin; cases hlin
  | sendeUnterbrechung _ _ => by rw [show geradlinig (Befehl.sendeUnterbrechung _ _) = false from rfl] at hlin; cases hlin
  | leiteLeitung _ _ _ => by rw [show geradlinig (Befehl.leiteLeitung _ _ _) = false from rfl] at hlin; cases hlin
  | emit _ _ => by rw [show geradlinig (Befehl.emit _ _) = false from rfl] at hlin; cases hlin
  | release _ _ _ _ _ => by rw [show geradlinig (Befehl.release _ _ _ _ _) = false from rfl] at hlin; cases hlin

end Gabbro.Core.Annahme.Klausel.Wirkung
