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
  | ruht => simp only [hs] at h; exact nomatch h
  | laeuft =>
      simp only [hs] at h
      cases hr : (s.lokal c).rueckgabe with
      | some val => simp only [hr] at h; exact nomatch h
      | none =>
          simp only [hr] at h
          cases hstop : (s.lokal c).stopp.isNone with
          | false => simp only [hstop, Bool.false_eq_true, if_false] at h; exact nomatch h
          | true =>
              simp only [hstop, if_true] at h
              exact List.mem_of_getElem? h
  | beendet aus => simp only [hs] at h; exact nomatch h

/-- The static function table parsed from flat code: name with body start and
    body length. Only `definiere` opens a body of `skip - 1` instructions; only
    `starte` followed by `ende` closes the top level. Anything else is refused,
    so checker-passing code has exactly the elaborated layout. -/
def defDaten : Befehl → Option (Identifier × Nat)
  | .definiere v1 v2 v3 v4 v5 v6 v7 v8 => some (v1, v5)
  | .literal v1 v2 => none
  | .binaer v1 v2 => none
  | .binden v1 v2 => none
  | .wahrheitswert v1 v2 => none
  | .lesen v1 v2 => none
  | .negativ v1 v2 => none
  | .negieren v1 => none
  | .verneinen v1 => none
  | .teilen v1 => none
  | .vergleichen v1 v2 => none
  | .springeWenn v1 v2 v3 => none
  | .zuweisen v1 v2 v3 => none
  | .zurueck v1 v2 => none
  | .springe v1 => none
  | .blockEnde v1 => none
  | .bindeWert v1 v2 v3 => none
  | .rufe v1 v2 v3 => none
  | .rueckVoid => none
  | .pruefeMass v1 => none
  | .setzePasszahl v1 v2 => none
  | .whileTest v1 v2 v3 => none
  | .forAnfang v1 v2 v3 v4 v5 v6 => none
  | .forTest v1 v2 => none
  | .forNaechster v1 v2 => none
  | .zurueckSprung v1 => none
  | .starte v1 => none
  | .ende => none
  | .baueArray v1 v2 v3 => none
  | .liesArray v1 v2 v3 => none
  | .baueTupel v1 v2 => none
  | .liesTupelfeld v1 v2 v3 => none
  | .bindeTupel v1 v2 v3 => none
  | .definiereRecord v1 v2 v3 => none
  | .baueRecord v1 v2 v3 v4 v5 => none
  | .liesRecordFeld v1 v2 v3 v4 v5 => none
  | .setzeRecordFeld v1 v2 v3 v4 v5 v6 => none
  | .definiereVariante v1 v2 v3 => none
  | .baueVariante v1 v2 v3 v4 v5 => none
  | .waehleVariante v1 v2 v3 v4 v5 => none
  | .textLiteral v1 v2 => none
  | .textConcat v1 v2 v3 => none
  | .textIndex v1 v2 => none
  | .substring v1 v2 => none
  | .textLength v1 v2 => none
  | .definiereTraeger v1 v2 v3 v4 => none
  | .optionIstBesetzt v1 v2 => none
  | .definiereEffektgruppe v1 => none
  | .waehleUmgebung v1 v2 v3 => none
  | .bindeRegion v1 v2 => none
  | .zugriff v1 => none
  | .faden v1 => none
  | .aussen v1 => none
  | .maskiere v1 v2 => none
  | .prioritaet v1 => none
  | .sendeUnterbrechung v1 v2 => none
  | .leiteLeitung v1 v2 v3 => none
  | .emit v1 v2 => none
  | .release v1 v2 v3 v4 v5 => none

def istStarte : Befehl → Bool
  | .starte v1 => true
  | .literal v1 v2 => false
  | .binaer v1 v2 => false
  | .binden v1 v2 => false
  | .wahrheitswert v1 v2 => false
  | .lesen v1 v2 => false
  | .negativ v1 v2 => false
  | .negieren v1 => false
  | .verneinen v1 => false
  | .teilen v1 => false
  | .vergleichen v1 v2 => false
  | .springeWenn v1 v2 v3 => false
  | .zuweisen v1 v2 v3 => false
  | .zurueck v1 v2 => false
  | .springe v1 => false
  | .blockEnde v1 => false
  | .bindeWert v1 v2 v3 => false
  | .definiere v1 v2 v3 v4 v5 v6 v7 v8 => false
  | .rufe v1 v2 v3 => false
  | .rueckVoid => false
  | .pruefeMass v1 => false
  | .setzePasszahl v1 v2 => false
  | .whileTest v1 v2 v3 => false
  | .forAnfang v1 v2 v3 v4 v5 v6 => false
  | .forTest v1 v2 => false
  | .forNaechster v1 v2 => false
  | .zurueckSprung v1 => false
  | .ende => false
  | .baueArray v1 v2 v3 => false
  | .liesArray v1 v2 v3 => false
  | .baueTupel v1 v2 => false
  | .liesTupelfeld v1 v2 v3 => false
  | .bindeTupel v1 v2 v3 => false
  | .definiereRecord v1 v2 v3 => false
  | .baueRecord v1 v2 v3 v4 v5 => false
  | .liesRecordFeld v1 v2 v3 v4 v5 => false
  | .setzeRecordFeld v1 v2 v3 v4 v5 v6 => false
  | .definiereVariante v1 v2 v3 => false
  | .baueVariante v1 v2 v3 v4 v5 => false
  | .waehleVariante v1 v2 v3 v4 v5 => false
  | .textLiteral v1 v2 => false
  | .textConcat v1 v2 v3 => false
  | .textIndex v1 v2 => false
  | .substring v1 v2 => false
  | .textLength v1 v2 => false
  | .definiereTraeger v1 v2 v3 v4 => false
  | .optionIstBesetzt v1 v2 => false
  | .definiereEffektgruppe v1 => false
  | .waehleUmgebung v1 v2 v3 => false
  | .bindeRegion v1 v2 => false
  | .zugriff v1 => false
  | .faden v1 => false
  | .aussen v1 => false
  | .maskiere v1 v2 => false
  | .prioritaet v1 => false
  | .sendeUnterbrechung v1 v2 => false
  | .leiteLeitung v1 v2 v3 => false
  | .emit v1 v2 => false
  | .release v1 v2 v3 v4 v5 => false

theorem istStarte_ist {b : Befehl} (h : istStarte b = true) :
    ∃ n, b = .starte n := by
  cases b with
  | literal v1 v2 =>
      rw [show istStarte (Befehl.literal v1 v2) = false from rfl] at h; cases h
  | binaer v1 v2 =>
      rw [show istStarte (Befehl.binaer v1 v2) = false from rfl] at h; cases h
  | binden v1 v2 =>
      rw [show istStarte (Befehl.binden v1 v2) = false from rfl] at h; cases h
  | wahrheitswert v1 v2 =>
      rw [show istStarte (Befehl.wahrheitswert v1 v2) = false from rfl] at h; cases h
  | lesen v1 v2 =>
      rw [show istStarte (Befehl.lesen v1 v2) = false from rfl] at h; cases h
  | negativ v1 v2 =>
      rw [show istStarte (Befehl.negativ v1 v2) = false from rfl] at h; cases h
  | negieren v1 =>
      rw [show istStarte (Befehl.negieren v1) = false from rfl] at h; cases h
  | verneinen v1 =>
      rw [show istStarte (Befehl.verneinen v1) = false from rfl] at h; cases h
  | teilen v1 =>
      rw [show istStarte (Befehl.teilen v1) = false from rfl] at h; cases h
  | vergleichen v1 v2 =>
      rw [show istStarte (Befehl.vergleichen v1 v2) = false from rfl] at h; cases h
  | springeWenn v1 v2 v3 =>
      rw [show istStarte (Befehl.springeWenn v1 v2 v3) = false from rfl] at h; cases h
  | zuweisen v1 v2 v3 =>
      rw [show istStarte (Befehl.zuweisen v1 v2 v3) = false from rfl] at h; cases h
  | zurueck v1 v2 =>
      rw [show istStarte (Befehl.zurueck v1 v2) = false from rfl] at h; cases h
  | springe v1 =>
      rw [show istStarte (Befehl.springe v1) = false from rfl] at h; cases h
  | blockEnde v1 =>
      rw [show istStarte (Befehl.blockEnde v1) = false from rfl] at h; cases h
  | bindeWert v1 v2 v3 =>
      rw [show istStarte (Befehl.bindeWert v1 v2 v3) = false from rfl] at h; cases h
  | definiere v1 v2 v3 v4 v5 v6 v7 v8 =>
      rw [show istStarte (Befehl.definiere v1 v2 v3 v4 v5 v6 v7 v8) = false from rfl] at h; cases h
  | rufe v1 v2 v3 =>
      rw [show istStarte (Befehl.rufe v1 v2 v3) = false from rfl] at h; cases h
  | rueckVoid =>
      rw [show istStarte (Befehl.rueckVoid) = false from rfl] at h; cases h
  | pruefeMass v1 =>
      rw [show istStarte (Befehl.pruefeMass v1) = false from rfl] at h; cases h
  | setzePasszahl v1 v2 =>
      rw [show istStarte (Befehl.setzePasszahl v1 v2) = false from rfl] at h; cases h
  | whileTest v1 v2 v3 =>
      rw [show istStarte (Befehl.whileTest v1 v2 v3) = false from rfl] at h; cases h
  | forAnfang v1 v2 v3 v4 v5 v6 =>
      rw [show istStarte (Befehl.forAnfang v1 v2 v3 v4 v5 v6) = false from rfl] at h; cases h
  | forTest v1 v2 =>
      rw [show istStarte (Befehl.forTest v1 v2) = false from rfl] at h; cases h
  | forNaechster v1 v2 =>
      rw [show istStarte (Befehl.forNaechster v1 v2) = false from rfl] at h; cases h
  | zurueckSprung v1 =>
      rw [show istStarte (Befehl.zurueckSprung v1) = false from rfl] at h; cases h
  | starte v1 => exact ⟨v1, rfl⟩
  | ende =>
      rw [show istStarte (Befehl.ende) = false from rfl] at h; cases h
  | baueArray v1 v2 v3 =>
      rw [show istStarte (Befehl.baueArray v1 v2 v3) = false from rfl] at h; cases h
  | liesArray v1 v2 v3 =>
      rw [show istStarte (Befehl.liesArray v1 v2 v3) = false from rfl] at h; cases h
  | baueTupel v1 v2 =>
      rw [show istStarte (Befehl.baueTupel v1 v2) = false from rfl] at h; cases h
  | liesTupelfeld v1 v2 v3 =>
      rw [show istStarte (Befehl.liesTupelfeld v1 v2 v3) = false from rfl] at h; cases h
  | bindeTupel v1 v2 v3 =>
      rw [show istStarte (Befehl.bindeTupel v1 v2 v3) = false from rfl] at h; cases h
  | definiereRecord v1 v2 v3 =>
      rw [show istStarte (Befehl.definiereRecord v1 v2 v3) = false from rfl] at h; cases h
  | baueRecord v1 v2 v3 v4 v5 =>
      rw [show istStarte (Befehl.baueRecord v1 v2 v3 v4 v5) = false from rfl] at h; cases h
  | liesRecordFeld v1 v2 v3 v4 v5 =>
      rw [show istStarte (Befehl.liesRecordFeld v1 v2 v3 v4 v5) = false from rfl] at h; cases h
  | setzeRecordFeld v1 v2 v3 v4 v5 v6 =>
      rw [show istStarte (Befehl.setzeRecordFeld v1 v2 v3 v4 v5 v6) = false from rfl] at h; cases h
  | definiereVariante v1 v2 v3 =>
      rw [show istStarte (Befehl.definiereVariante v1 v2 v3) = false from rfl] at h; cases h
  | baueVariante v1 v2 v3 v4 v5 =>
      rw [show istStarte (Befehl.baueVariante v1 v2 v3 v4 v5) = false from rfl] at h; cases h
  | waehleVariante v1 v2 v3 v4 v5 =>
      rw [show istStarte (Befehl.waehleVariante v1 v2 v3 v4 v5) = false from rfl] at h; cases h
  | textLiteral v1 v2 =>
      rw [show istStarte (Befehl.textLiteral v1 v2) = false from rfl] at h; cases h
  | textConcat v1 v2 v3 =>
      rw [show istStarte (Befehl.textConcat v1 v2 v3) = false from rfl] at h; cases h
  | textIndex v1 v2 =>
      rw [show istStarte (Befehl.textIndex v1 v2) = false from rfl] at h; cases h
  | substring v1 v2 =>
      rw [show istStarte (Befehl.substring v1 v2) = false from rfl] at h; cases h
  | textLength v1 v2 =>
      rw [show istStarte (Befehl.textLength v1 v2) = false from rfl] at h; cases h
  | definiereTraeger v1 v2 v3 v4 =>
      rw [show istStarte (Befehl.definiereTraeger v1 v2 v3 v4) = false from rfl] at h; cases h
  | optionIstBesetzt v1 v2 =>
      rw [show istStarte (Befehl.optionIstBesetzt v1 v2) = false from rfl] at h; cases h
  | definiereEffektgruppe v1 =>
      rw [show istStarte (Befehl.definiereEffektgruppe v1) = false from rfl] at h; cases h
  | waehleUmgebung v1 v2 v3 =>
      rw [show istStarte (Befehl.waehleUmgebung v1 v2 v3) = false from rfl] at h; cases h
  | bindeRegion v1 v2 =>
      rw [show istStarte (Befehl.bindeRegion v1 v2) = false from rfl] at h; cases h
  | zugriff v1 =>
      rw [show istStarte (Befehl.zugriff v1) = false from rfl] at h; cases h
  | faden v1 =>
      rw [show istStarte (Befehl.faden v1) = false from rfl] at h; cases h
  | aussen v1 =>
      rw [show istStarte (Befehl.aussen v1) = false from rfl] at h; cases h
  | maskiere v1 v2 =>
      rw [show istStarte (Befehl.maskiere v1 v2) = false from rfl] at h; cases h
  | prioritaet v1 =>
      rw [show istStarte (Befehl.prioritaet v1) = false from rfl] at h; cases h
  | sendeUnterbrechung v1 v2 =>
      rw [show istStarte (Befehl.sendeUnterbrechung v1 v2) = false from rfl] at h; cases h
  | leiteLeitung v1 v2 v3 =>
      rw [show istStarte (Befehl.leiteLeitung v1 v2 v3) = false from rfl] at h; cases h
  | emit v1 v2 =>
      rw [show istStarte (Befehl.emit v1 v2) = false from rfl] at h; cases h
  | release v1 v2 v3 v4 v5 =>
      rw [show istStarte (Befehl.release v1 v2 v3 v4 v5) = false from rfl] at h; cases h

theorem defDaten_ist {b : Befehl} {name : Identifier} {skip : Nat}
    (h : defDaten b = some (name, skip)) :
    ∃ params result globale misstAbstieg ruft effects,
      b = .definiere name params result globale skip misstAbstieg ruft effects := by
  cases b with
  | definiere v1 v2 v3 v4 v5 v6 v7 v8 =>
      have hr : defDaten (.definiere v1 v2 v3 v4 v5 v6 v7 v8) = some (v1, v5) := rfl
      rw [hr] at h
      have e1 : v1 = name := congrArg Prod.fst (Option.some.inj h)
      have e2 : v5 = skip := congrArg Prod.snd (Option.some.inj h)
      subst e1
      subst e2
      exact ⟨_, _, _, _, _, _, rfl⟩
  | literal v1 v2 =>
      rw [show defDaten (Befehl.literal v1 v2) = none from rfl] at h; cases h
  | binaer v1 v2 =>
      rw [show defDaten (Befehl.binaer v1 v2) = none from rfl] at h; cases h
  | binden v1 v2 =>
      rw [show defDaten (Befehl.binden v1 v2) = none from rfl] at h; cases h
  | wahrheitswert v1 v2 =>
      rw [show defDaten (Befehl.wahrheitswert v1 v2) = none from rfl] at h; cases h
  | lesen v1 v2 =>
      rw [show defDaten (Befehl.lesen v1 v2) = none from rfl] at h; cases h
  | negativ v1 v2 =>
      rw [show defDaten (Befehl.negativ v1 v2) = none from rfl] at h; cases h
  | negieren v1 =>
      rw [show defDaten (Befehl.negieren v1) = none from rfl] at h; cases h
  | verneinen v1 =>
      rw [show defDaten (Befehl.verneinen v1) = none from rfl] at h; cases h
  | teilen v1 =>
      rw [show defDaten (Befehl.teilen v1) = none from rfl] at h; cases h
  | vergleichen v1 v2 =>
      rw [show defDaten (Befehl.vergleichen v1 v2) = none from rfl] at h; cases h
  | springeWenn v1 v2 v3 =>
      rw [show defDaten (Befehl.springeWenn v1 v2 v3) = none from rfl] at h; cases h
  | zuweisen v1 v2 v3 =>
      rw [show defDaten (Befehl.zuweisen v1 v2 v3) = none from rfl] at h; cases h
  | zurueck v1 v2 =>
      rw [show defDaten (Befehl.zurueck v1 v2) = none from rfl] at h; cases h
  | springe v1 =>
      rw [show defDaten (Befehl.springe v1) = none from rfl] at h; cases h
  | blockEnde v1 =>
      rw [show defDaten (Befehl.blockEnde v1) = none from rfl] at h; cases h
  | bindeWert v1 v2 v3 =>
      rw [show defDaten (Befehl.bindeWert v1 v2 v3) = none from rfl] at h; cases h
  | rufe v1 v2 v3 =>
      rw [show defDaten (Befehl.rufe v1 v2 v3) = none from rfl] at h; cases h
  | rueckVoid =>
      rw [show defDaten (Befehl.rueckVoid) = none from rfl] at h; cases h
  | pruefeMass v1 =>
      rw [show defDaten (Befehl.pruefeMass v1) = none from rfl] at h; cases h
  | setzePasszahl v1 v2 =>
      rw [show defDaten (Befehl.setzePasszahl v1 v2) = none from rfl] at h; cases h
  | whileTest v1 v2 v3 =>
      rw [show defDaten (Befehl.whileTest v1 v2 v3) = none from rfl] at h; cases h
  | forAnfang v1 v2 v3 v4 v5 v6 =>
      rw [show defDaten (Befehl.forAnfang v1 v2 v3 v4 v5 v6) = none from rfl] at h; cases h
  | forTest v1 v2 =>
      rw [show defDaten (Befehl.forTest v1 v2) = none from rfl] at h; cases h
  | forNaechster v1 v2 =>
      rw [show defDaten (Befehl.forNaechster v1 v2) = none from rfl] at h; cases h
  | zurueckSprung v1 =>
      rw [show defDaten (Befehl.zurueckSprung v1) = none from rfl] at h; cases h
  | starte v1 =>
      rw [show defDaten (Befehl.starte v1) = none from rfl] at h; cases h
  | ende =>
      rw [show defDaten (Befehl.ende) = none from rfl] at h; cases h
  | baueArray v1 v2 v3 =>
      rw [show defDaten (Befehl.baueArray v1 v2 v3) = none from rfl] at h; cases h
  | liesArray v1 v2 v3 =>
      rw [show defDaten (Befehl.liesArray v1 v2 v3) = none from rfl] at h; cases h
  | baueTupel v1 v2 =>
      rw [show defDaten (Befehl.baueTupel v1 v2) = none from rfl] at h; cases h
  | liesTupelfeld v1 v2 v3 =>
      rw [show defDaten (Befehl.liesTupelfeld v1 v2 v3) = none from rfl] at h; cases h
  | bindeTupel v1 v2 v3 =>
      rw [show defDaten (Befehl.bindeTupel v1 v2 v3) = none from rfl] at h; cases h
  | definiereRecord v1 v2 v3 =>
      rw [show defDaten (Befehl.definiereRecord v1 v2 v3) = none from rfl] at h; cases h
  | baueRecord v1 v2 v3 v4 v5 =>
      rw [show defDaten (Befehl.baueRecord v1 v2 v3 v4 v5) = none from rfl] at h; cases h
  | liesRecordFeld v1 v2 v3 v4 v5 =>
      rw [show defDaten (Befehl.liesRecordFeld v1 v2 v3 v4 v5) = none from rfl] at h; cases h
  | setzeRecordFeld v1 v2 v3 v4 v5 v6 =>
      rw [show defDaten (Befehl.setzeRecordFeld v1 v2 v3 v4 v5 v6) = none from rfl] at h; cases h
  | definiereVariante v1 v2 v3 =>
      rw [show defDaten (Befehl.definiereVariante v1 v2 v3) = none from rfl] at h; cases h
  | baueVariante v1 v2 v3 v4 v5 =>
      rw [show defDaten (Befehl.baueVariante v1 v2 v3 v4 v5) = none from rfl] at h; cases h
  | waehleVariante v1 v2 v3 v4 v5 =>
      rw [show defDaten (Befehl.waehleVariante v1 v2 v3 v4 v5) = none from rfl] at h; cases h
  | textLiteral v1 v2 =>
      rw [show defDaten (Befehl.textLiteral v1 v2) = none from rfl] at h; cases h
  | textConcat v1 v2 v3 =>
      rw [show defDaten (Befehl.textConcat v1 v2 v3) = none from rfl] at h; cases h
  | textIndex v1 v2 =>
      rw [show defDaten (Befehl.textIndex v1 v2) = none from rfl] at h; cases h
  | substring v1 v2 =>
      rw [show defDaten (Befehl.substring v1 v2) = none from rfl] at h; cases h
  | textLength v1 v2 =>
      rw [show defDaten (Befehl.textLength v1 v2) = none from rfl] at h; cases h
  | definiereTraeger v1 v2 v3 v4 =>
      rw [show defDaten (Befehl.definiereTraeger v1 v2 v3 v4) = none from rfl] at h; cases h
  | optionIstBesetzt v1 v2 =>
      rw [show defDaten (Befehl.optionIstBesetzt v1 v2) = none from rfl] at h; cases h
  | definiereEffektgruppe v1 =>
      rw [show defDaten (Befehl.definiereEffektgruppe v1) = none from rfl] at h; cases h
  | waehleUmgebung v1 v2 v3 =>
      rw [show defDaten (Befehl.waehleUmgebung v1 v2 v3) = none from rfl] at h; cases h
  | bindeRegion v1 v2 =>
      rw [show defDaten (Befehl.bindeRegion v1 v2) = none from rfl] at h; cases h
  | zugriff v1 =>
      rw [show defDaten (Befehl.zugriff v1) = none from rfl] at h; cases h
  | faden v1 =>
      rw [show defDaten (Befehl.faden v1) = none from rfl] at h; cases h
  | aussen v1 =>
      rw [show defDaten (Befehl.aussen v1) = none from rfl] at h; cases h
  | maskiere v1 v2 =>
      rw [show defDaten (Befehl.maskiere v1 v2) = none from rfl] at h; cases h
  | prioritaet v1 =>
      rw [show defDaten (Befehl.prioritaet v1) = none from rfl] at h; cases h
  | sendeUnterbrechung v1 v2 =>
      rw [show defDaten (Befehl.sendeUnterbrechung v1 v2) = none from rfl] at h; cases h
  | leiteLeitung v1 v2 v3 =>
      rw [show defDaten (Befehl.leiteLeitung v1 v2 v3) = none from rfl] at h; cases h
  | emit v1 v2 =>
      rw [show defDaten (Befehl.emit v1 v2) = none from rfl] at h; cases h
  | release v1 v2 v3 v4 v5 =>
      rw [show defDaten (Befehl.release v1 v2 v3 v4 v5) = none from rfl] at h; cases h

def istEnde : Befehl → Bool
  | .ende => true
  | .literal v1 v2 => false
  | .binaer v1 v2 => false
  | .binden v1 v2 => false
  | .wahrheitswert v1 v2 => false
  | .lesen v1 v2 => false
  | .negativ v1 v2 => false
  | .negieren v1 => false
  | .verneinen v1 => false
  | .teilen v1 => false
  | .vergleichen v1 v2 => false
  | .springeWenn v1 v2 v3 => false
  | .zuweisen v1 v2 v3 => false
  | .zurueck v1 v2 => false
  | .springe v1 => false
  | .blockEnde v1 => false
  | .bindeWert v1 v2 v3 => false
  | .definiere v1 v2 v3 v4 v5 v6 v7 v8 => false
  | .rufe v1 v2 v3 => false
  | .rueckVoid => false
  | .pruefeMass v1 => false
  | .setzePasszahl v1 v2 => false
  | .whileTest v1 v2 v3 => false
  | .forAnfang v1 v2 v3 v4 v5 v6 => false
  | .forTest v1 v2 => false
  | .forNaechster v1 v2 => false
  | .zurueckSprung v1 => false
  | .starte v1 => false
  | .baueArray v1 v2 v3 => false
  | .liesArray v1 v2 v3 => false
  | .baueTupel v1 v2 => false
  | .liesTupelfeld v1 v2 v3 => false
  | .bindeTupel v1 v2 v3 => false
  | .definiereRecord v1 v2 v3 => false
  | .baueRecord v1 v2 v3 v4 v5 => false
  | .liesRecordFeld v1 v2 v3 v4 v5 => false
  | .setzeRecordFeld v1 v2 v3 v4 v5 v6 => false
  | .definiereVariante v1 v2 v3 => false
  | .baueVariante v1 v2 v3 v4 v5 => false
  | .waehleVariante v1 v2 v3 v4 v5 => false
  | .textLiteral v1 v2 => false
  | .textConcat v1 v2 v3 => false
  | .textIndex v1 v2 => false
  | .substring v1 v2 => false
  | .textLength v1 v2 => false
  | .definiereTraeger v1 v2 v3 v4 => false
  | .optionIstBesetzt v1 v2 => false
  | .definiereEffektgruppe v1 => false
  | .waehleUmgebung v1 v2 v3 => false
  | .bindeRegion v1 v2 => false
  | .zugriff v1 => false
  | .faden v1 => false
  | .aussen v1 => false
  | .maskiere v1 v2 => false
  | .prioritaet v1 => false
  | .sendeUnterbrechung v1 v2 => false
  | .leiteLeitung v1 v2 v3 => false
  | .emit v1 v2 => false
  | .release v1 v2 v3 v4 v5 => false

theorem istEnde_ist {b : Befehl} (h : istEnde b = true) : b = .ende := by
  cases b with
  | ende => rfl
  | literal v1 v2 =>
      rw [show istEnde (Befehl.literal v1 v2) = false from rfl] at h; cases h
  | binaer v1 v2 =>
      rw [show istEnde (Befehl.binaer v1 v2) = false from rfl] at h; cases h
  | binden v1 v2 =>
      rw [show istEnde (Befehl.binden v1 v2) = false from rfl] at h; cases h
  | wahrheitswert v1 v2 =>
      rw [show istEnde (Befehl.wahrheitswert v1 v2) = false from rfl] at h; cases h
  | lesen v1 v2 =>
      rw [show istEnde (Befehl.lesen v1 v2) = false from rfl] at h; cases h
  | negativ v1 v2 =>
      rw [show istEnde (Befehl.negativ v1 v2) = false from rfl] at h; cases h
  | negieren v1 =>
      rw [show istEnde (Befehl.negieren v1) = false from rfl] at h; cases h
  | verneinen v1 =>
      rw [show istEnde (Befehl.verneinen v1) = false from rfl] at h; cases h
  | teilen v1 =>
      rw [show istEnde (Befehl.teilen v1) = false from rfl] at h; cases h
  | vergleichen v1 v2 =>
      rw [show istEnde (Befehl.vergleichen v1 v2) = false from rfl] at h; cases h
  | springeWenn v1 v2 v3 =>
      rw [show istEnde (Befehl.springeWenn v1 v2 v3) = false from rfl] at h; cases h
  | zuweisen v1 v2 v3 =>
      rw [show istEnde (Befehl.zuweisen v1 v2 v3) = false from rfl] at h; cases h
  | zurueck v1 v2 =>
      rw [show istEnde (Befehl.zurueck v1 v2) = false from rfl] at h; cases h
  | springe v1 =>
      rw [show istEnde (Befehl.springe v1) = false from rfl] at h; cases h
  | blockEnde v1 =>
      rw [show istEnde (Befehl.blockEnde v1) = false from rfl] at h; cases h
  | bindeWert v1 v2 v3 =>
      rw [show istEnde (Befehl.bindeWert v1 v2 v3) = false from rfl] at h; cases h
  | definiere v1 v2 v3 v4 v5 v6 v7 v8 =>
      rw [show istEnde (Befehl.definiere v1 v2 v3 v4 v5 v6 v7 v8) = false from rfl] at h; cases h
  | rufe v1 v2 v3 =>
      rw [show istEnde (Befehl.rufe v1 v2 v3) = false from rfl] at h; cases h
  | rueckVoid =>
      rw [show istEnde (Befehl.rueckVoid) = false from rfl] at h; cases h
  | pruefeMass v1 =>
      rw [show istEnde (Befehl.pruefeMass v1) = false from rfl] at h; cases h
  | setzePasszahl v1 v2 =>
      rw [show istEnde (Befehl.setzePasszahl v1 v2) = false from rfl] at h; cases h
  | whileTest v1 v2 v3 =>
      rw [show istEnde (Befehl.whileTest v1 v2 v3) = false from rfl] at h; cases h
  | forAnfang v1 v2 v3 v4 v5 v6 =>
      rw [show istEnde (Befehl.forAnfang v1 v2 v3 v4 v5 v6) = false from rfl] at h; cases h
  | forTest v1 v2 =>
      rw [show istEnde (Befehl.forTest v1 v2) = false from rfl] at h; cases h
  | forNaechster v1 v2 =>
      rw [show istEnde (Befehl.forNaechster v1 v2) = false from rfl] at h; cases h
  | zurueckSprung v1 =>
      rw [show istEnde (Befehl.zurueckSprung v1) = false from rfl] at h; cases h
  | starte v1 =>
      rw [show istEnde (Befehl.starte v1) = false from rfl] at h; cases h
  | baueArray v1 v2 v3 =>
      rw [show istEnde (Befehl.baueArray v1 v2 v3) = false from rfl] at h; cases h
  | liesArray v1 v2 v3 =>
      rw [show istEnde (Befehl.liesArray v1 v2 v3) = false from rfl] at h; cases h
  | baueTupel v1 v2 =>
      rw [show istEnde (Befehl.baueTupel v1 v2) = false from rfl] at h; cases h
  | liesTupelfeld v1 v2 v3 =>
      rw [show istEnde (Befehl.liesTupelfeld v1 v2 v3) = false from rfl] at h; cases h
  | bindeTupel v1 v2 v3 =>
      rw [show istEnde (Befehl.bindeTupel v1 v2 v3) = false from rfl] at h; cases h
  | definiereRecord v1 v2 v3 =>
      rw [show istEnde (Befehl.definiereRecord v1 v2 v3) = false from rfl] at h; cases h
  | baueRecord v1 v2 v3 v4 v5 =>
      rw [show istEnde (Befehl.baueRecord v1 v2 v3 v4 v5) = false from rfl] at h; cases h
  | liesRecordFeld v1 v2 v3 v4 v5 =>
      rw [show istEnde (Befehl.liesRecordFeld v1 v2 v3 v4 v5) = false from rfl] at h; cases h
  | setzeRecordFeld v1 v2 v3 v4 v5 v6 =>
      rw [show istEnde (Befehl.setzeRecordFeld v1 v2 v3 v4 v5 v6) = false from rfl] at h; cases h
  | definiereVariante v1 v2 v3 =>
      rw [show istEnde (Befehl.definiereVariante v1 v2 v3) = false from rfl] at h; cases h
  | baueVariante v1 v2 v3 v4 v5 =>
      rw [show istEnde (Befehl.baueVariante v1 v2 v3 v4 v5) = false from rfl] at h; cases h
  | waehleVariante v1 v2 v3 v4 v5 =>
      rw [show istEnde (Befehl.waehleVariante v1 v2 v3 v4 v5) = false from rfl] at h; cases h
  | textLiteral v1 v2 =>
      rw [show istEnde (Befehl.textLiteral v1 v2) = false from rfl] at h; cases h
  | textConcat v1 v2 v3 =>
      rw [show istEnde (Befehl.textConcat v1 v2 v3) = false from rfl] at h; cases h
  | textIndex v1 v2 =>
      rw [show istEnde (Befehl.textIndex v1 v2) = false from rfl] at h; cases h
  | substring v1 v2 =>
      rw [show istEnde (Befehl.substring v1 v2) = false from rfl] at h; cases h
  | textLength v1 v2 =>
      rw [show istEnde (Befehl.textLength v1 v2) = false from rfl] at h; cases h
  | definiereTraeger v1 v2 v3 v4 =>
      rw [show istEnde (Befehl.definiereTraeger v1 v2 v3 v4) = false from rfl] at h; cases h
  | optionIstBesetzt v1 v2 =>
      rw [show istEnde (Befehl.optionIstBesetzt v1 v2) = false from rfl] at h; cases h
  | definiereEffektgruppe v1 =>
      rw [show istEnde (Befehl.definiereEffektgruppe v1) = false from rfl] at h; cases h
  | waehleUmgebung v1 v2 v3 =>
      rw [show istEnde (Befehl.waehleUmgebung v1 v2 v3) = false from rfl] at h; cases h
  | bindeRegion v1 v2 =>
      rw [show istEnde (Befehl.bindeRegion v1 v2) = false from rfl] at h; cases h
  | zugriff v1 =>
      rw [show istEnde (Befehl.zugriff v1) = false from rfl] at h; cases h
  | faden v1 =>
      rw [show istEnde (Befehl.faden v1) = false from rfl] at h; cases h
  | aussen v1 =>
      rw [show istEnde (Befehl.aussen v1) = false from rfl] at h; cases h
  | maskiere v1 v2 =>
      rw [show istEnde (Befehl.maskiere v1 v2) = false from rfl] at h; cases h
  | prioritaet v1 =>
      rw [show istEnde (Befehl.prioritaet v1) = false from rfl] at h; cases h
  | sendeUnterbrechung v1 v2 =>
      rw [show istEnde (Befehl.sendeUnterbrechung v1 v2) = false from rfl] at h; cases h
  | leiteLeitung v1 v2 v3 =>
      rw [show istEnde (Befehl.leiteLeitung v1 v2 v3) = false from rfl] at h; cases h
  | emit v1 v2 =>
      rw [show istEnde (Befehl.emit v1 v2) = false from rfl] at h; cases h
  | release v1 v2 v3 v4 v5 =>
      rw [show istEnde (Befehl.release v1 v2 v3 v4 v5) = false from rfl] at h; cases h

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
                | none => none
                | some b1 =>
                    if istEnde b1 then
                      if code[pos + 2]? = none then some [] else none
                    else none
              else none

/-- The body slice of a parsed function, empty for unknown names. -/
def koerperVon (code : List Befehl) (name : Identifier) : List Befehl :=
  match (parseStruktur code 0 (code.length + 1)).bind
      (·.find? (fun e => decide (e.1.val = name.val))) with
  | none => []
  | some (_, start, len) => (code.drop start).take len

def rufName : Befehl → Option Identifier
  | .rufe v1 v2 v3 => some v1
  | .literal v1 v2 => none
  | .binaer v1 v2 => none
  | .binden v1 v2 => none
  | .wahrheitswert v1 v2 => none
  | .lesen v1 v2 => none
  | .negativ v1 v2 => none
  | .negieren v1 => none
  | .verneinen v1 => none
  | .teilen v1 => none
  | .vergleichen v1 v2 => none
  | .springeWenn v1 v2 v3 => none
  | .zuweisen v1 v2 v3 => none
  | .zurueck v1 v2 => none
  | .springe v1 => none
  | .blockEnde v1 => none
  | .bindeWert v1 v2 v3 => none
  | .definiere v1 v2 v3 v4 v5 v6 v7 v8 => none
  | .rueckVoid => none
  | .pruefeMass v1 => none
  | .setzePasszahl v1 v2 => none
  | .whileTest v1 v2 v3 => none
  | .forAnfang v1 v2 v3 v4 v5 v6 => none
  | .forTest v1 v2 => none
  | .forNaechster v1 v2 => none
  | .zurueckSprung v1 => none
  | .starte v1 => none
  | .ende => none
  | .baueArray v1 v2 v3 => none
  | .liesArray v1 v2 v3 => none
  | .baueTupel v1 v2 => none
  | .liesTupelfeld v1 v2 v3 => none
  | .bindeTupel v1 v2 v3 => none
  | .definiereRecord v1 v2 v3 => none
  | .baueRecord v1 v2 v3 v4 v5 => none
  | .liesRecordFeld v1 v2 v3 v4 v5 => none
  | .setzeRecordFeld v1 v2 v3 v4 v5 v6 => none
  | .definiereVariante v1 v2 v3 => none
  | .baueVariante v1 v2 v3 v4 v5 => none
  | .waehleVariante v1 v2 v3 v4 v5 => none
  | .textLiteral v1 v2 => none
  | .textConcat v1 v2 v3 => none
  | .textIndex v1 v2 => none
  | .substring v1 v2 => none
  | .textLength v1 v2 => none
  | .definiereTraeger v1 v2 v3 v4 => none
  | .optionIstBesetzt v1 v2 => none
  | .definiereEffektgruppe v1 => none
  | .waehleUmgebung v1 v2 v3 => none
  | .bindeRegion v1 v2 => none
  | .zugriff v1 => none
  | .faden v1 => none
  | .aussen v1 => none
  | .maskiere v1 v2 => none
  | .prioritaet v1 => none
  | .sendeUnterbrechung v1 v2 => none
  | .leiteLeitung v1 v2 v3 => none
  | .emit v1 v2 => none
  | .release v1 v2 v3 v4 v5 => none

def starteName : Befehl → Option Identifier
  | .starte v1 => some v1
  | .literal v1 v2 => none
  | .binaer v1 v2 => none
  | .binden v1 v2 => none
  | .wahrheitswert v1 v2 => none
  | .lesen v1 v2 => none
  | .negativ v1 v2 => none
  | .negieren v1 => none
  | .verneinen v1 => none
  | .teilen v1 => none
  | .vergleichen v1 v2 => none
  | .springeWenn v1 v2 v3 => none
  | .zuweisen v1 v2 v3 => none
  | .zurueck v1 v2 => none
  | .springe v1 => none
  | .blockEnde v1 => none
  | .bindeWert v1 v2 v3 => none
  | .definiere v1 v2 v3 v4 v5 v6 v7 v8 => none
  | .rufe v1 v2 v3 => none
  | .rueckVoid => none
  | .pruefeMass v1 => none
  | .setzePasszahl v1 v2 => none
  | .whileTest v1 v2 v3 => none
  | .forAnfang v1 v2 v3 v4 v5 v6 => none
  | .forTest v1 v2 => none
  | .forNaechster v1 v2 => none
  | .zurueckSprung v1 => none
  | .ende => none
  | .baueArray v1 v2 v3 => none
  | .liesArray v1 v2 v3 => none
  | .baueTupel v1 v2 => none
  | .liesTupelfeld v1 v2 v3 => none
  | .bindeTupel v1 v2 v3 => none
  | .definiereRecord v1 v2 v3 => none
  | .baueRecord v1 v2 v3 v4 v5 => none
  | .liesRecordFeld v1 v2 v3 v4 v5 => none
  | .setzeRecordFeld v1 v2 v3 v4 v5 v6 => none
  | .definiereVariante v1 v2 v3 => none
  | .baueVariante v1 v2 v3 v4 v5 => none
  | .waehleVariante v1 v2 v3 v4 v5 => none
  | .textLiteral v1 v2 => none
  | .textConcat v1 v2 v3 => none
  | .textIndex v1 v2 => none
  | .substring v1 v2 => none
  | .textLength v1 v2 => none
  | .definiereTraeger v1 v2 v3 v4 => none
  | .optionIstBesetzt v1 v2 => none
  | .definiereEffektgruppe v1 => none
  | .waehleUmgebung v1 v2 v3 => none
  | .bindeRegion v1 v2 => none
  | .zugriff v1 => none
  | .faden v1 => none
  | .aussen v1 => none
  | .maskiere v1 v2 => none
  | .prioritaet v1 => none
  | .sendeUnterbrechung v1 v2 => none
  | .leiteLeitung v1 v2 v3 => none
  | .emit v1 v2 => none
  | .release v1 v2 v3 v4 v5 => none

def rufDaten : Befehl → Option (Identifier × List (Ty .value) × Option (Ty .value))
  | .rufe v1 v2 v3 => some (v1, v2, v3)
  | .literal v1 v2 => none
  | .binaer v1 v2 => none
  | .binden v1 v2 => none
  | .wahrheitswert v1 v2 => none
  | .lesen v1 v2 => none
  | .negativ v1 v2 => none
  | .negieren v1 => none
  | .verneinen v1 => none
  | .teilen v1 => none
  | .vergleichen v1 v2 => none
  | .springeWenn v1 v2 v3 => none
  | .zuweisen v1 v2 v3 => none
  | .zurueck v1 v2 => none
  | .springe v1 => none
  | .blockEnde v1 => none
  | .bindeWert v1 v2 v3 => none
  | .definiere v1 v2 v3 v4 v5 v6 v7 v8 => none
  | .rueckVoid => none
  | .pruefeMass v1 => none
  | .setzePasszahl v1 v2 => none
  | .whileTest v1 v2 v3 => none
  | .forAnfang v1 v2 v3 v4 v5 v6 => none
  | .forTest v1 v2 => none
  | .forNaechster v1 v2 => none
  | .zurueckSprung v1 => none
  | .starte v1 => none
  | .ende => none
  | .baueArray v1 v2 v3 => none
  | .liesArray v1 v2 v3 => none
  | .baueTupel v1 v2 => none
  | .liesTupelfeld v1 v2 v3 => none
  | .bindeTupel v1 v2 v3 => none
  | .definiereRecord v1 v2 v3 => none
  | .baueRecord v1 v2 v3 v4 v5 => none
  | .liesRecordFeld v1 v2 v3 v4 v5 => none
  | .setzeRecordFeld v1 v2 v3 v4 v5 v6 => none
  | .definiereVariante v1 v2 v3 => none
  | .baueVariante v1 v2 v3 v4 v5 => none
  | .waehleVariante v1 v2 v3 v4 v5 => none
  | .textLiteral v1 v2 => none
  | .textConcat v1 v2 v3 => none
  | .textIndex v1 v2 => none
  | .substring v1 v2 => none
  | .textLength v1 v2 => none
  | .definiereTraeger v1 v2 v3 v4 => none
  | .optionIstBesetzt v1 v2 => none
  | .definiereEffektgruppe v1 => none
  | .waehleUmgebung v1 v2 v3 => none
  | .bindeRegion v1 v2 => none
  | .zugriff v1 => none
  | .faden v1 => none
  | .aussen v1 => none
  | .maskiere v1 v2 => none
  | .prioritaet v1 => none
  | .sendeUnterbrechung v1 v2 => none
  | .leiteLeitung v1 v2 v3 => none
  | .emit v1 v2 => none
  | .release v1 v2 v3 v4 v5 => none

def defDatenVoll : Befehl → Option (Identifier × List (Ty .value) × Option (Ty .value))
  | .definiere v1 v2 v3 v4 v5 v6 v7 v8 => some (v1, v2, v3)
  | .literal v1 v2 => none
  | .binaer v1 v2 => none
  | .binden v1 v2 => none
  | .wahrheitswert v1 v2 => none
  | .lesen v1 v2 => none
  | .negativ v1 v2 => none
  | .negieren v1 => none
  | .verneinen v1 => none
  | .teilen v1 => none
  | .vergleichen v1 v2 => none
  | .springeWenn v1 v2 v3 => none
  | .zuweisen v1 v2 v3 => none
  | .zurueck v1 v2 => none
  | .springe v1 => none
  | .blockEnde v1 => none
  | .bindeWert v1 v2 v3 => none
  | .rufe v1 v2 v3 => none
  | .rueckVoid => none
  | .pruefeMass v1 => none
  | .setzePasszahl v1 v2 => none
  | .whileTest v1 v2 v3 => none
  | .forAnfang v1 v2 v3 v4 v5 v6 => none
  | .forTest v1 v2 => none
  | .forNaechster v1 v2 => none
  | .zurueckSprung v1 => none
  | .starte v1 => none
  | .ende => none
  | .baueArray v1 v2 v3 => none
  | .liesArray v1 v2 v3 => none
  | .baueTupel v1 v2 => none
  | .liesTupelfeld v1 v2 v3 => none
  | .bindeTupel v1 v2 v3 => none
  | .definiereRecord v1 v2 v3 => none
  | .baueRecord v1 v2 v3 v4 v5 => none
  | .liesRecordFeld v1 v2 v3 v4 v5 => none
  | .setzeRecordFeld v1 v2 v3 v4 v5 v6 => none
  | .definiereVariante v1 v2 v3 => none
  | .baueVariante v1 v2 v3 v4 v5 => none
  | .waehleVariante v1 v2 v3 v4 v5 => none
  | .textLiteral v1 v2 => none
  | .textConcat v1 v2 v3 => none
  | .textIndex v1 v2 => none
  | .substring v1 v2 => none
  | .textLength v1 v2 => none
  | .definiereTraeger v1 v2 v3 v4 => none
  | .optionIstBesetzt v1 v2 => none
  | .definiereEffektgruppe v1 => none
  | .waehleUmgebung v1 v2 v3 => none
  | .bindeRegion v1 v2 => none
  | .zugriff v1 => none
  | .faden v1 => none
  | .aussen v1 => none
  | .maskiere v1 v2 => none
  | .prioritaet v1 => none
  | .sendeUnterbrechung v1 v2 => none
  | .leiteLeitung v1 v2 v3 => none
  | .emit v1 v2 => none
  | .release v1 v2 v3 v4 v5 => none

/-- The remaining static cost from offset `k`: the rest of the body plus the
    leaf costs of the call sites at or after `k`. -/

/-- Call sites of a body with their offsets, in order. -/
def rufStellenAux : List Befehl → Nat → List (Nat × Identifier)
  | [], _ => []
  | b :: rest, k =>
      match rufName b with
      | some name => (k, name) :: rufStellenAux rest (k + 1)
      | none => rufStellenAux rest (k + 1)

/-- Call sites of a body slice with their offsets, in order. -/
def rufStellen (body : List Befehl) : List (Nat × Identifier) :=
  rufStellenAux body 0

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
  (code.find? fun b => istStarte b).bind starteName

/-- Straight-line body instructions: exactly one program-counter step forward
    (`pc + 1`) or a call or a return, never a jump, a definition, a start or a
    stop. Every behavioural bound (cost, limit, exits) is proved over bodies
    built only from these. -/
def geradlinig : Befehl → Bool
  | .literal v1 v2 => true
  | .binaer v1 v2 => true
  | .binden v1 v2 => true
  | .wahrheitswert v1 v2 => true
  | .lesen v1 v2 => true
  | .negativ v1 v2 => true
  | .negieren v1 => true
  | .verneinen v1 => true
  | .teilen v1 => true
  | .vergleichen v1 v2 => true
  | .springeWenn v1 v2 v3 => false
  | .zuweisen v1 v2 v3 => true
  | .zurueck v1 v2 => true
  | .springe v1 => false
  | .blockEnde v1 => true
  | .bindeWert v1 v2 v3 => true
  | .definiere v1 v2 v3 v4 v5 v6 v7 v8 => false
  | .rufe v1 v2 v3 => true
  | .rueckVoid => true
  | .pruefeMass v1 => false
  | .setzePasszahl v1 v2 => false
  | .whileTest v1 v2 v3 => false
  | .forAnfang v1 v2 v3 v4 v5 v6 => false
  | .forTest v1 v2 => false
  | .forNaechster v1 v2 => false
  | .zurueckSprung v1 => false
  | .starte v1 => false
  | .ende => false
  | .baueArray v1 v2 v3 => false
  | .liesArray v1 v2 v3 => false
  | .baueTupel v1 v2 => false
  | .liesTupelfeld v1 v2 v3 => false
  | .bindeTupel v1 v2 v3 => false
  | .definiereRecord v1 v2 v3 => false
  | .baueRecord v1 v2 v3 v4 v5 => false
  | .liesRecordFeld v1 v2 v3 v4 v5 => false
  | .setzeRecordFeld v1 v2 v3 v4 v5 v6 => false
  | .definiereVariante v1 v2 v3 => false
  | .baueVariante v1 v2 v3 v4 v5 => false
  | .waehleVariante v1 v2 v3 v4 v5 => false
  | .textLiteral v1 v2 => false
  | .textConcat v1 v2 v3 => false
  | .textIndex v1 v2 => false
  | .substring v1 v2 => false
  | .textLength v1 v2 => false
  | .definiereTraeger v1 v2 v3 v4 => false
  | .optionIstBesetzt v1 v2 => false
  | .definiereEffektgruppe v1 => false
  | .waehleUmgebung v1 v2 v3 => false
  | .bindeRegion v1 v2 => false
  | .zugriff v1 => false
  | .faden v1 => false
  | .aussen v1 => false
  | .maskiere v1 v2 => false
  | .prioritaet v1 => false
  | .sendeUnterbrechung v1 v2 => false
  | .leiteLeitung v1 v2 v3 => false
  | .emit v1 v2 => false
  | .release v1 v2 v3 v4 v5 => false

def istRueckkehr : Befehl → Bool
  | .rueckVoid => true
  | .zurueck v1 v2 => true
  | .literal v1 v2 => false
  | .binaer v1 v2 => false
  | .binden v1 v2 => false
  | .wahrheitswert v1 v2 => false
  | .lesen v1 v2 => false
  | .negativ v1 v2 => false
  | .negieren v1 => false
  | .verneinen v1 => false
  | .teilen v1 => false
  | .vergleichen v1 v2 => false
  | .springeWenn v1 v2 v3 => false
  | .zuweisen v1 v2 v3 => false
  | .springe v1 => false
  | .blockEnde v1 => false
  | .bindeWert v1 v2 v3 => false
  | .definiere v1 v2 v3 v4 v5 v6 v7 v8 => false
  | .rufe v1 v2 v3 => false
  | .pruefeMass v1 => false
  | .setzePasszahl v1 v2 => false
  | .whileTest v1 v2 v3 => false
  | .forAnfang v1 v2 v3 v4 v5 v6 => false
  | .forTest v1 v2 => false
  | .forNaechster v1 v2 => false
  | .zurueckSprung v1 => false
  | .starte v1 => false
  | .ende => false
  | .baueArray v1 v2 v3 => false
  | .liesArray v1 v2 v3 => false
  | .baueTupel v1 v2 => false
  | .liesTupelfeld v1 v2 v3 => false
  | .bindeTupel v1 v2 v3 => false
  | .definiereRecord v1 v2 v3 => false
  | .baueRecord v1 v2 v3 v4 v5 => false
  | .liesRecordFeld v1 v2 v3 v4 v5 => false
  | .setzeRecordFeld v1 v2 v3 v4 v5 v6 => false
  | .definiereVariante v1 v2 v3 => false
  | .baueVariante v1 v2 v3 v4 v5 => false
  | .waehleVariante v1 v2 v3 v4 v5 => false
  | .textLiteral v1 v2 => false
  | .textConcat v1 v2 v3 => false
  | .textIndex v1 v2 => false
  | .substring v1 v2 => false
  | .textLength v1 v2 => false
  | .definiereTraeger v1 v2 v3 v4 => false
  | .optionIstBesetzt v1 v2 => false
  | .definiereEffektgruppe v1 => false
  | .waehleUmgebung v1 v2 v3 => false
  | .bindeRegion v1 v2 => false
  | .zugriff v1 => false
  | .faden v1 => false
  | .aussen v1 => false
  | .maskiere v1 v2 => false
  | .prioritaet v1 => false
  | .sendeUnterbrechung v1 v2 => false
  | .leiteLeitung v1 v2 v3 => false
  | .emit v1 v2 => false
  | .release v1 v2 v3 v4 v5 => false

theorem geradlinig_pc {b : Befehl} {frame : Rahmen} {live : Nat → Bool}
    (hlin : geradlinig b = true) (hret : istRueckkehr b = false)
    (hruf : ∀ name args bind, b ≠ .rufe name args bind) :
    (b.auswerten frame live).pc = frame.pc + 1 := by
  cases b with
  | literal v1 v2 => rfl
  | binaer v1 v2 => rfl
  | binden v1 v2 => rfl
  | wahrheitswert v1 v2 => rfl
  | lesen v1 v2 => rfl
  | negativ v1 v2 => rfl
  | negieren v1 => rfl
  | verneinen v1 => rfl
  | teilen v1 => rfl
  | vergleichen v1 v2 => rfl
  | springeWenn v1 v2 v3 =>
      rw [show geradlinig (Befehl.springeWenn v1 v2 v3) = false from rfl] at hlin; cases hlin
  | zuweisen v1 v2 v3 => rfl
  | zurueck v1 v2 =>
      rw [show istRueckkehr (Befehl.zurueck v1 v2) = true from rfl] at hret; cases hret
  | springe v1 =>
      rw [show geradlinig (Befehl.springe v1) = false from rfl] at hlin; cases hlin
  | blockEnde v1 => rfl
  | bindeWert v1 v2 v3 => rfl
  | definiere v1 v2 v3 v4 v5 v6 v7 v8 =>
      rw [show geradlinig (Befehl.definiere v1 v2 v3 v4 v5 v6 v7 v8) = false from rfl] at hlin; cases hlin
  | rufe n a b => exact False.elim (hruf n a b rfl)
  | rueckVoid =>
      rw [show istRueckkehr (Befehl.rueckVoid) = true from rfl] at hret; cases hret
  | pruefeMass v1 =>
      rw [show geradlinig (Befehl.pruefeMass v1) = false from rfl] at hlin; cases hlin
  | setzePasszahl v1 v2 =>
      rw [show geradlinig (Befehl.setzePasszahl v1 v2) = false from rfl] at hlin; cases hlin
  | whileTest v1 v2 v3 =>
      rw [show geradlinig (Befehl.whileTest v1 v2 v3) = false from rfl] at hlin; cases hlin
  | forAnfang v1 v2 v3 v4 v5 v6 =>
      rw [show geradlinig (Befehl.forAnfang v1 v2 v3 v4 v5 v6) = false from rfl] at hlin; cases hlin
  | forTest v1 v2 =>
      rw [show geradlinig (Befehl.forTest v1 v2) = false from rfl] at hlin; cases hlin
  | forNaechster v1 v2 =>
      rw [show geradlinig (Befehl.forNaechster v1 v2) = false from rfl] at hlin; cases hlin
  | zurueckSprung v1 =>
      rw [show geradlinig (Befehl.zurueckSprung v1) = false from rfl] at hlin; cases hlin
  | starte v1 =>
      rw [show geradlinig (Befehl.starte v1) = false from rfl] at hlin; cases hlin
  | ende =>
      rw [show geradlinig (Befehl.ende) = false from rfl] at hlin; cases hlin
  | baueArray v1 v2 v3 =>
      rw [show geradlinig (Befehl.baueArray v1 v2 v3) = false from rfl] at hlin; cases hlin
  | liesArray v1 v2 v3 =>
      rw [show geradlinig (Befehl.liesArray v1 v2 v3) = false from rfl] at hlin; cases hlin
  | baueTupel v1 v2 =>
      rw [show geradlinig (Befehl.baueTupel v1 v2) = false from rfl] at hlin; cases hlin
  | liesTupelfeld v1 v2 v3 =>
      rw [show geradlinig (Befehl.liesTupelfeld v1 v2 v3) = false from rfl] at hlin; cases hlin
  | bindeTupel v1 v2 v3 =>
      rw [show geradlinig (Befehl.bindeTupel v1 v2 v3) = false from rfl] at hlin; cases hlin
  | definiereRecord v1 v2 v3 =>
      rw [show geradlinig (Befehl.definiereRecord v1 v2 v3) = false from rfl] at hlin; cases hlin
  | baueRecord v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.baueRecord v1 v2 v3 v4 v5) = false from rfl] at hlin; cases hlin
  | liesRecordFeld v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.liesRecordFeld v1 v2 v3 v4 v5) = false from rfl] at hlin; cases hlin
  | setzeRecordFeld v1 v2 v3 v4 v5 v6 =>
      rw [show geradlinig (Befehl.setzeRecordFeld v1 v2 v3 v4 v5 v6) = false from rfl] at hlin; cases hlin
  | definiereVariante v1 v2 v3 =>
      rw [show geradlinig (Befehl.definiereVariante v1 v2 v3) = false from rfl] at hlin; cases hlin
  | baueVariante v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.baueVariante v1 v2 v3 v4 v5) = false from rfl] at hlin; cases hlin
  | waehleVariante v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.waehleVariante v1 v2 v3 v4 v5) = false from rfl] at hlin; cases hlin
  | textLiteral v1 v2 =>
      rw [show geradlinig (Befehl.textLiteral v1 v2) = false from rfl] at hlin; cases hlin
  | textConcat v1 v2 v3 =>
      rw [show geradlinig (Befehl.textConcat v1 v2 v3) = false from rfl] at hlin; cases hlin
  | textIndex v1 v2 =>
      rw [show geradlinig (Befehl.textIndex v1 v2) = false from rfl] at hlin; cases hlin
  | substring v1 v2 =>
      rw [show geradlinig (Befehl.substring v1 v2) = false from rfl] at hlin; cases hlin
  | textLength v1 v2 =>
      rw [show geradlinig (Befehl.textLength v1 v2) = false from rfl] at hlin; cases hlin
  | definiereTraeger v1 v2 v3 v4 =>
      rw [show geradlinig (Befehl.definiereTraeger v1 v2 v3 v4) = false from rfl] at hlin; cases hlin
  | optionIstBesetzt v1 v2 =>
      rw [show geradlinig (Befehl.optionIstBesetzt v1 v2) = false from rfl] at hlin; cases hlin
  | definiereEffektgruppe v1 =>
      rw [show geradlinig (Befehl.definiereEffektgruppe v1) = false from rfl] at hlin; cases hlin
  | waehleUmgebung v1 v2 v3 =>
      rw [show geradlinig (Befehl.waehleUmgebung v1 v2 v3) = false from rfl] at hlin; cases hlin
  | bindeRegion v1 v2 =>
      rw [show geradlinig (Befehl.bindeRegion v1 v2) = false from rfl] at hlin; cases hlin
  | zugriff v1 =>
      rw [show geradlinig (Befehl.zugriff v1) = false from rfl] at hlin; cases hlin
  | faden v1 =>
      rw [show geradlinig (Befehl.faden v1) = false from rfl] at hlin; cases hlin
  | aussen v1 =>
      rw [show geradlinig (Befehl.aussen v1) = false from rfl] at hlin; cases hlin
  | maskiere v1 v2 =>
      rw [show geradlinig (Befehl.maskiere v1 v2) = false from rfl] at hlin; cases hlin
  | prioritaet v1 =>
      rw [show geradlinig (Befehl.prioritaet v1) = false from rfl] at hlin; cases hlin
  | sendeUnterbrechung v1 v2 =>
      rw [show geradlinig (Befehl.sendeUnterbrechung v1 v2) = false from rfl] at hlin; cases hlin
  | leiteLeitung v1 v2 v3 =>
      rw [show geradlinig (Befehl.leiteLeitung v1 v2 v3) = false from rfl] at hlin; cases hlin
  | emit v1 v2 =>
      rw [show geradlinig (Befehl.emit v1 v2) = false from rfl] at hlin; cases hlin
  | release v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.release v1 v2 v3 v4 v5) = false from rfl] at hlin; cases hlin

theorem geradlinig_stapel {b : Befehl} {frame : Rahmen} {live : Nat → Bool}
    (hlin : geradlinig b = true)
    (hruf : ∀ name args bind, b ≠ .rufe name args bind)
    (hret : istRueckkehr b = false) :
    (b.auswerten frame live).fortsetzungen = frame.fortsetzungen := by
  cases b with
  | literal v1 v2 => rfl
  | binaer v1 v2 => rfl
  | binden v1 v2 => rfl
  | wahrheitswert v1 v2 => rfl
  | lesen v1 v2 => rfl
  | negativ v1 v2 => rfl
  | negieren v1 => rfl
  | verneinen v1 => rfl
  | teilen v1 => rfl
  | vergleichen v1 v2 => rfl
  | springeWenn v1 v2 v3 =>
      rw [show geradlinig (Befehl.springeWenn v1 v2 v3) = false from rfl] at hlin; cases hlin
  | zuweisen v1 v2 v3 => rfl
  | zurueck v1 v2 =>
      rw [show istRueckkehr (Befehl.zurueck v1 v2) = true from rfl] at hret; cases hret
  | springe v1 =>
      rw [show geradlinig (Befehl.springe v1) = false from rfl] at hlin; cases hlin
  | blockEnde v1 => rfl
  | bindeWert v1 v2 v3 => rfl
  | definiere v1 v2 v3 v4 v5 v6 v7 v8 =>
      rw [show geradlinig (Befehl.definiere v1 v2 v3 v4 v5 v6 v7 v8) = false from rfl] at hlin; cases hlin
  | rufe n a b => exact False.elim (hruf n a b rfl)
  | rueckVoid =>
      rw [show istRueckkehr (Befehl.rueckVoid) = true from rfl] at hret; cases hret
  | pruefeMass v1 =>
      rw [show geradlinig (Befehl.pruefeMass v1) = false from rfl] at hlin; cases hlin
  | setzePasszahl v1 v2 =>
      rw [show geradlinig (Befehl.setzePasszahl v1 v2) = false from rfl] at hlin; cases hlin
  | whileTest v1 v2 v3 =>
      rw [show geradlinig (Befehl.whileTest v1 v2 v3) = false from rfl] at hlin; cases hlin
  | forAnfang v1 v2 v3 v4 v5 v6 =>
      rw [show geradlinig (Befehl.forAnfang v1 v2 v3 v4 v5 v6) = false from rfl] at hlin; cases hlin
  | forTest v1 v2 =>
      rw [show geradlinig (Befehl.forTest v1 v2) = false from rfl] at hlin; cases hlin
  | forNaechster v1 v2 =>
      rw [show geradlinig (Befehl.forNaechster v1 v2) = false from rfl] at hlin; cases hlin
  | zurueckSprung v1 =>
      rw [show geradlinig (Befehl.zurueckSprung v1) = false from rfl] at hlin; cases hlin
  | starte v1 =>
      rw [show geradlinig (Befehl.starte v1) = false from rfl] at hlin; cases hlin
  | ende =>
      rw [show geradlinig (Befehl.ende) = false from rfl] at hlin; cases hlin
  | baueArray v1 v2 v3 =>
      rw [show geradlinig (Befehl.baueArray v1 v2 v3) = false from rfl] at hlin; cases hlin
  | liesArray v1 v2 v3 =>
      rw [show geradlinig (Befehl.liesArray v1 v2 v3) = false from rfl] at hlin; cases hlin
  | baueTupel v1 v2 =>
      rw [show geradlinig (Befehl.baueTupel v1 v2) = false from rfl] at hlin; cases hlin
  | liesTupelfeld v1 v2 v3 =>
      rw [show geradlinig (Befehl.liesTupelfeld v1 v2 v3) = false from rfl] at hlin; cases hlin
  | bindeTupel v1 v2 v3 =>
      rw [show geradlinig (Befehl.bindeTupel v1 v2 v3) = false from rfl] at hlin; cases hlin
  | definiereRecord v1 v2 v3 =>
      rw [show geradlinig (Befehl.definiereRecord v1 v2 v3) = false from rfl] at hlin; cases hlin
  | baueRecord v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.baueRecord v1 v2 v3 v4 v5) = false from rfl] at hlin; cases hlin
  | liesRecordFeld v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.liesRecordFeld v1 v2 v3 v4 v5) = false from rfl] at hlin; cases hlin
  | setzeRecordFeld v1 v2 v3 v4 v5 v6 =>
      rw [show geradlinig (Befehl.setzeRecordFeld v1 v2 v3 v4 v5 v6) = false from rfl] at hlin; cases hlin
  | definiereVariante v1 v2 v3 =>
      rw [show geradlinig (Befehl.definiereVariante v1 v2 v3) = false from rfl] at hlin; cases hlin
  | baueVariante v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.baueVariante v1 v2 v3 v4 v5) = false from rfl] at hlin; cases hlin
  | waehleVariante v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.waehleVariante v1 v2 v3 v4 v5) = false from rfl] at hlin; cases hlin
  | textLiteral v1 v2 =>
      rw [show geradlinig (Befehl.textLiteral v1 v2) = false from rfl] at hlin; cases hlin
  | textConcat v1 v2 v3 =>
      rw [show geradlinig (Befehl.textConcat v1 v2 v3) = false from rfl] at hlin; cases hlin
  | textIndex v1 v2 =>
      rw [show geradlinig (Befehl.textIndex v1 v2) = false from rfl] at hlin; cases hlin
  | substring v1 v2 =>
      rw [show geradlinig (Befehl.substring v1 v2) = false from rfl] at hlin; cases hlin
  | textLength v1 v2 =>
      rw [show geradlinig (Befehl.textLength v1 v2) = false from rfl] at hlin; cases hlin
  | definiereTraeger v1 v2 v3 v4 =>
      rw [show geradlinig (Befehl.definiereTraeger v1 v2 v3 v4) = false from rfl] at hlin; cases hlin
  | optionIstBesetzt v1 v2 =>
      rw [show geradlinig (Befehl.optionIstBesetzt v1 v2) = false from rfl] at hlin; cases hlin
  | definiereEffektgruppe v1 =>
      rw [show geradlinig (Befehl.definiereEffektgruppe v1) = false from rfl] at hlin; cases hlin
  | waehleUmgebung v1 v2 v3 =>
      rw [show geradlinig (Befehl.waehleUmgebung v1 v2 v3) = false from rfl] at hlin; cases hlin
  | bindeRegion v1 v2 =>
      rw [show geradlinig (Befehl.bindeRegion v1 v2) = false from rfl] at hlin; cases hlin
  | zugriff v1 =>
      rw [show geradlinig (Befehl.zugriff v1) = false from rfl] at hlin; cases hlin
  | faden v1 =>
      rw [show geradlinig (Befehl.faden v1) = false from rfl] at hlin; cases hlin
  | aussen v1 =>
      rw [show geradlinig (Befehl.aussen v1) = false from rfl] at hlin; cases hlin
  | maskiere v1 v2 =>
      rw [show geradlinig (Befehl.maskiere v1 v2) = false from rfl] at hlin; cases hlin
  | prioritaet v1 =>
      rw [show geradlinig (Befehl.prioritaet v1) = false from rfl] at hlin; cases hlin
  | sendeUnterbrechung v1 v2 =>
      rw [show geradlinig (Befehl.sendeUnterbrechung v1 v2) = false from rfl] at hlin; cases hlin
  | leiteLeitung v1 v2 v3 =>
      rw [show geradlinig (Befehl.leiteLeitung v1 v2 v3) = false from rfl] at hlin; cases hlin
  | emit v1 v2 =>
      rw [show geradlinig (Befehl.emit v1 v2) = false from rfl] at hlin; cases hlin
  | release v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.release v1 v2 v3 v4 v5) = false from rfl] at hlin; cases hlin

theorem geradlinig_funktion {b : Befehl} {frame : Rahmen} {live : Nat → Bool}
    (hlin : geradlinig b = true)
    (hruf : ∀ name args bind, b ≠ .rufe name args bind)
    (hret : istRueckkehr b = false) :
    (b.auswerten frame live).funktion = frame.funktion := by
  cases b with
  | literal v1 v2 => rfl
  | binaer v1 v2 => rfl
  | binden v1 v2 => rfl
  | wahrheitswert v1 v2 => rfl
  | lesen v1 v2 => rfl
  | negativ v1 v2 => rfl
  | negieren v1 => rfl
  | verneinen v1 => rfl
  | teilen v1 => rfl
  | vergleichen v1 v2 => rfl
  | springeWenn v1 v2 v3 =>
      rw [show geradlinig (Befehl.springeWenn v1 v2 v3) = false from rfl] at hlin; cases hlin
  | zuweisen v1 v2 v3 => rfl
  | zurueck v1 v2 =>
      rw [show istRueckkehr (Befehl.zurueck v1 v2) = true from rfl] at hret; cases hret
  | springe v1 =>
      rw [show geradlinig (Befehl.springe v1) = false from rfl] at hlin; cases hlin
  | blockEnde v1 => rfl
  | bindeWert v1 v2 v3 => rfl
  | definiere v1 v2 v3 v4 v5 v6 v7 v8 =>
      rw [show geradlinig (Befehl.definiere v1 v2 v3 v4 v5 v6 v7 v8) = false from rfl] at hlin; cases hlin
  | rufe n a b => exact False.elim (hruf n a b rfl)
  | rueckVoid =>
      rw [show istRueckkehr (Befehl.rueckVoid) = true from rfl] at hret; cases hret
  | pruefeMass v1 =>
      rw [show geradlinig (Befehl.pruefeMass v1) = false from rfl] at hlin; cases hlin
  | setzePasszahl v1 v2 =>
      rw [show geradlinig (Befehl.setzePasszahl v1 v2) = false from rfl] at hlin; cases hlin
  | whileTest v1 v2 v3 =>
      rw [show geradlinig (Befehl.whileTest v1 v2 v3) = false from rfl] at hlin; cases hlin
  | forAnfang v1 v2 v3 v4 v5 v6 =>
      rw [show geradlinig (Befehl.forAnfang v1 v2 v3 v4 v5 v6) = false from rfl] at hlin; cases hlin
  | forTest v1 v2 =>
      rw [show geradlinig (Befehl.forTest v1 v2) = false from rfl] at hlin; cases hlin
  | forNaechster v1 v2 =>
      rw [show geradlinig (Befehl.forNaechster v1 v2) = false from rfl] at hlin; cases hlin
  | zurueckSprung v1 =>
      rw [show geradlinig (Befehl.zurueckSprung v1) = false from rfl] at hlin; cases hlin
  | starte v1 =>
      rw [show geradlinig (Befehl.starte v1) = false from rfl] at hlin; cases hlin
  | ende =>
      rw [show geradlinig (Befehl.ende) = false from rfl] at hlin; cases hlin
  | baueArray v1 v2 v3 =>
      rw [show geradlinig (Befehl.baueArray v1 v2 v3) = false from rfl] at hlin; cases hlin
  | liesArray v1 v2 v3 =>
      rw [show geradlinig (Befehl.liesArray v1 v2 v3) = false from rfl] at hlin; cases hlin
  | baueTupel v1 v2 =>
      rw [show geradlinig (Befehl.baueTupel v1 v2) = false from rfl] at hlin; cases hlin
  | liesTupelfeld v1 v2 v3 =>
      rw [show geradlinig (Befehl.liesTupelfeld v1 v2 v3) = false from rfl] at hlin; cases hlin
  | bindeTupel v1 v2 v3 =>
      rw [show geradlinig (Befehl.bindeTupel v1 v2 v3) = false from rfl] at hlin; cases hlin
  | definiereRecord v1 v2 v3 =>
      rw [show geradlinig (Befehl.definiereRecord v1 v2 v3) = false from rfl] at hlin; cases hlin
  | baueRecord v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.baueRecord v1 v2 v3 v4 v5) = false from rfl] at hlin; cases hlin
  | liesRecordFeld v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.liesRecordFeld v1 v2 v3 v4 v5) = false from rfl] at hlin; cases hlin
  | setzeRecordFeld v1 v2 v3 v4 v5 v6 =>
      rw [show geradlinig (Befehl.setzeRecordFeld v1 v2 v3 v4 v5 v6) = false from rfl] at hlin; cases hlin
  | definiereVariante v1 v2 v3 =>
      rw [show geradlinig (Befehl.definiereVariante v1 v2 v3) = false from rfl] at hlin; cases hlin
  | baueVariante v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.baueVariante v1 v2 v3 v4 v5) = false from rfl] at hlin; cases hlin
  | waehleVariante v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.waehleVariante v1 v2 v3 v4 v5) = false from rfl] at hlin; cases hlin
  | textLiteral v1 v2 =>
      rw [show geradlinig (Befehl.textLiteral v1 v2) = false from rfl] at hlin; cases hlin
  | textConcat v1 v2 v3 =>
      rw [show geradlinig (Befehl.textConcat v1 v2 v3) = false from rfl] at hlin; cases hlin
  | textIndex v1 v2 =>
      rw [show geradlinig (Befehl.textIndex v1 v2) = false from rfl] at hlin; cases hlin
  | substring v1 v2 =>
      rw [show geradlinig (Befehl.substring v1 v2) = false from rfl] at hlin; cases hlin
  | textLength v1 v2 =>
      rw [show geradlinig (Befehl.textLength v1 v2) = false from rfl] at hlin; cases hlin
  | definiereTraeger v1 v2 v3 v4 =>
      rw [show geradlinig (Befehl.definiereTraeger v1 v2 v3 v4) = false from rfl] at hlin; cases hlin
  | optionIstBesetzt v1 v2 =>
      rw [show geradlinig (Befehl.optionIstBesetzt v1 v2) = false from rfl] at hlin; cases hlin
  | definiereEffektgruppe v1 =>
      rw [show geradlinig (Befehl.definiereEffektgruppe v1) = false from rfl] at hlin; cases hlin
  | waehleUmgebung v1 v2 v3 =>
      rw [show geradlinig (Befehl.waehleUmgebung v1 v2 v3) = false from rfl] at hlin; cases hlin
  | bindeRegion v1 v2 =>
      rw [show geradlinig (Befehl.bindeRegion v1 v2) = false from rfl] at hlin; cases hlin
  | zugriff v1 =>
      rw [show geradlinig (Befehl.zugriff v1) = false from rfl] at hlin; cases hlin
  | faden v1 =>
      rw [show geradlinig (Befehl.faden v1) = false from rfl] at hlin; cases hlin
  | aussen v1 =>
      rw [show geradlinig (Befehl.aussen v1) = false from rfl] at hlin; cases hlin
  | maskiere v1 v2 =>
      rw [show geradlinig (Befehl.maskiere v1 v2) = false from rfl] at hlin; cases hlin
  | prioritaet v1 =>
      rw [show geradlinig (Befehl.prioritaet v1) = false from rfl] at hlin; cases hlin
  | sendeUnterbrechung v1 v2 =>
      rw [show geradlinig (Befehl.sendeUnterbrechung v1 v2) = false from rfl] at hlin; cases hlin
  | leiteLeitung v1 v2 v3 =>
      rw [show geradlinig (Befehl.leiteLeitung v1 v2 v3) = false from rfl] at hlin; cases hlin
  | emit v1 v2 =>
      rw [show geradlinig (Befehl.emit v1 v2) = false from rfl] at hlin; cases hlin
  | release v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.release v1 v2 v3 v4 v5) = false from rfl] at hlin; cases hlin

end Gabbro.Core.Annahme.Klausel.Wirkung
