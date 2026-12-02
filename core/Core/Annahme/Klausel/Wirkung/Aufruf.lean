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

def eindeutigeNamen (code : List Befehl) : Bool :=
  match parseStruktur code 0 (code.length + 1) with
  | none => false
  | some tab => decide ((tab.map (fun e => e.1.val)).Nodup)

/-- The static one-level call cost of `haupt`: the remaining cost from offset
    zero. Every site executes at most once and every callee is a leaf. -/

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

def starteZiel (code : List Befehl) : Option Identifier :=
  (code.find? fun b => istStarte b).bind starteName

/-- Straight-line body instructions: exactly one program-counter step forward
    (`pc + 1`) or a call or a return, never a jump, a definition, a start or a
    stop. Every behavioural bound (cost, limit, exits) is proved over bodies
    built only from these. -/

end Gabbro.Core.Annahme.Klausel.Wirkung
