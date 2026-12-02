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
  | literal _ _ => simp only [istStarte] at h
  | binaer _ _ => simp only [istStarte] at h
  | binden _ _ => simp only [istStarte] at h
  | wahrheitswert _ _ => simp only [istStarte] at h
  | lesen _ _ => simp only [istStarte] at h
  | negativ _ _ => simp only [istStarte] at h
  | negieren _ => simp only [istStarte] at h
  | verneinen _ => simp only [istStarte] at h
  | teilen _ => simp only [istStarte] at h
  | vergleichen _ _ => simp only [istStarte] at h
  | springeWenn _ _ _ => simp only [istStarte] at h
  | zuweisen _ _ _ => simp only [istStarte] at h
  | zurueck _ _ => simp only [istStarte] at h
  | springe _ => simp only [istStarte] at h
  | blockEnde _ => simp only [istStarte] at h
  | bindeWert _ _ _ => simp only [istStarte] at h
  | definiere _ _ _ _ _ _ _ _ => simp only [istStarte] at h
  | rufe _ _ _ => simp only [istStarte] at h
  | rueckVoid => simp only [istStarte] at h
  | pruefeMass _ => simp only [istStarte] at h
  | setzePasszahl _ _ => simp only [istStarte] at h
  | whileTest _ _ _ => simp only [istStarte] at h
  | forAnfang _ _ _ _ _ => simp only [istStarte] at h
  | forTest _ _ => simp only [istStarte] at h
  | forNaechster _ _ => simp only [istStarte] at h
  | zurueckSprung _ => simp only [istStarte] at h
  | ende => simp only [istStarte] at h
  | baueArray _ _ _ => simp only [istStarte] at h
  | liesArray _ _ _ => simp only [istStarte] at h
  | baueTupel _ _ => simp only [istStarte] at h
  | liesTupelfeld _ _ _ => simp only [istStarte] at h
  | bindeTupel _ _ _ => simp only [istStarte] at h
  | definiereRecord _ _ _ => simp only [istStarte] at h
  | baueRecord _ _ _ _ _ => simp only [istStarte] at h
  | liesRecordFeld _ _ _ _ _ => simp only [istStarte] at h
  | setzeRecordFeld _ _ _ _ _ _ => simp only [istStarte] at h
  | definiereVariante _ _ _ => simp only [istStarte] at h
  | baueVariante _ _ _ _ _ => simp only [istStarte] at h
  | waehleVariante _ _ _ _ _ => simp only [istStarte] at h
  | textLiteral _ _ => simp only [istStarte] at h
  | textConcat _ _ _ => simp only [istStarte] at h
  | textIndex _ _ => simp only [istStarte] at h
  | substring _ _ => simp only [istStarte] at h
  | textLength _ _ => simp only [istStarte] at h
  | definiereTraeger _ _ _ _ => simp only [istStarte] at h
  | optionIstBesetzt _ _ => simp only [istStarte] at h
  | definiereEffektgruppe _ => simp only [istStarte] at h
  | waehleUmgebung _ _ _ => simp only [istStarte] at h
  | bindeRegion _ _ => simp only [istStarte] at h
  | zugriff _ => simp only [istStarte] at h
  | faden _ => simp only [istStarte] at h
  | aussen _ => simp only [istStarte] at h
  | maskiere _ _ => simp only [istStarte] at h
  | prioritaet _ => simp only [istStarte] at h
  | sendeUnterbrechung _ _ => simp only [istStarte] at h
  | leiteLeitung _ _ _ => simp only [istStarte] at h
  | emit _ _ => simp only [istStarte] at h
  | release _ _ _ _ _ => simp only [istStarte] at h

theorem defDaten_ist {b : Befehl} {name : Identifier} {skip : Nat}
    (h : defDaten b = some (name, skip)) :
    ∃ params result globale misstAbstieg ruft effects,
      b = .definiere name params result globale skip misstAbstieg ruft effects := by
  cases b with
  | definiere ps r g gl sk m ru ef =>
      simp only [defDaten] at h
      cases Option.some.inj h
      exact ⟨_, _, _, _, _, _, rfl⟩
  | literal _ _ => simp only [defDaten] at h
  | binaer _ _ => simp only [defDaten] at h
  | binden _ _ => simp only [defDaten] at h
  | wahrheitswert _ _ => simp only [defDaten] at h
  | lesen _ _ => simp only [defDaten] at h
  | negativ _ _ => simp only [defDaten] at h
  | negieren _ => simp only [defDaten] at h
  | verneinen _ => simp only [defDaten] at h
  | teilen _ => simp only [defDaten] at h
  | vergleichen _ _ => simp only [defDaten] at h
  | springeWenn _ _ _ => simp only [defDaten] at h
  | zuweisen _ _ _ => simp only [defDaten] at h
  | zurueck _ _ => simp only [defDaten] at h
  | springe _ => simp only [defDaten] at h
  | blockEnde _ => simp only [defDaten] at h
  | bindeWert _ _ _ => simp only [defDaten] at h
  | rufe _ _ _ => simp only [defDaten] at h
  | rueckVoid => simp only [defDaten] at h
  | pruefeMass _ => simp only [defDaten] at h
  | setzePasszahl _ _ => simp only [defDaten] at h
  | whileTest _ _ _ => simp only [defDaten] at h
  | forAnfang _ _ _ _ _ => simp only [defDaten] at h
  | forTest _ _ => simp only [defDaten] at h
  | forNaechster _ _ => simp only [defDaten] at h
  | zurueckSprung _ => simp only [defDaten] at h
  | starte _ => simp only [defDaten] at h
  | ende => simp only [defDaten] at h
  | baueArray _ _ _ => simp only [defDaten] at h
  | liesArray _ _ _ => simp only [defDaten] at h
  | baueTupel _ _ => simp only [defDaten] at h
  | liesTupelfeld _ _ _ => simp only [defDaten] at h
  | bindeTupel _ _ _ => simp only [defDaten] at h
  | definiereRecord _ _ _ => simp only [defDaten] at h
  | baueRecord _ _ _ _ _ => simp only [defDaten] at h
  | liesRecordFeld _ _ _ _ _ => simp only [defDaten] at h
  | setzeRecordFeld _ _ _ _ _ _ => simp only [defDaten] at h
  | definiereVariante _ _ _ => simp only [defDaten] at h
  | baueVariante _ _ _ _ _ => simp only [defDaten] at h
  | waehleVariante _ _ _ _ _ => simp only [defDaten] at h
  | textLiteral _ _ => simp only [defDaten] at h
  | textConcat _ _ _ => simp only [defDaten] at h
  | textIndex _ _ => simp only [defDaten] at h
  | substring _ _ => simp only [defDaten] at h
  | textLength _ _ => simp only [defDaten] at h
  | definiereTraeger _ _ _ _ => simp only [defDaten] at h
  | optionIstBesetzt _ _ => simp only [defDaten] at h
  | definiereEffektgruppe _ => simp only [defDaten] at h
  | waehleUmgebung _ _ _ => simp only [defDaten] at h
  | bindeRegion _ _ => simp only [defDaten] at h
  | zugriff _ => simp only [defDaten] at h
  | faden _ => simp only [defDaten] at h
  | aussen _ => simp only [defDaten] at h
  | maskiere _ _ => simp only [defDaten] at h
  | prioritaet _ => simp only [defDaten] at h
  | sendeUnterbrechung _ _ => simp only [defDaten] at h
  | leiteLeitung _ _ _ => simp only [defDaten] at h
  | emit _ _ => simp only [defDaten] at h
  | release _ _ _ _ _ => simp only [defDaten] at h

/-- An end instruction. -/
def istEnde : Befehl → Bool
  | .ende => true
  | _ => false

theorem istEnde_ist {b : Befehl} (h : istEnde b = true) : b = .ende := by
  cases b with
  | ende => rfl
  | literal _ _ => simp only [istEnde] at h
  | binaer _ _ => simp only [istEnde] at h
  | binden _ _ => simp only [istEnde] at h
  | wahrheitswert _ _ => simp only [istEnde] at h
  | lesen _ _ => simp only [istEnde] at h
  | negativ _ _ => simp only [istEnde] at h
  | negieren _ => simp only [istEnde] at h
  | verneinen _ => simp only [istEnde] at h
  | teilen _ => simp only [istEnde] at h
  | vergleichen _ _ => simp only [istEnde] at h
  | springeWenn _ _ _ => simp only [istEnde] at h
  | zuweisen _ _ _ => simp only [istEnde] at h
  | zurueck _ _ => simp only [istEnde] at h
  | springe _ => simp only [istEnde] at h
  | blockEnde _ => simp only [istEnde] at h
  | bindeWert _ _ _ => simp only [istEnde] at h
  | definiere _ _ _ _ _ _ _ _ => simp only [istEnde] at h
  | rufe _ _ _ => simp only [istEnde] at h
  | rueckVoid => simp only [istEnde] at h
  | pruefeMass _ => simp only [istEnde] at h
  | setzePasszahl _ _ => simp only [istEnde] at h
  | whileTest _ _ _ => simp only [istEnde] at h
  | forAnfang _ _ _ _ _ => simp only [istEnde] at h
  | forTest _ _ => simp only [istEnde] at h
  | forNaechster _ _ => simp only [istEnde] at h
  | zurueckSprung _ => simp only [istEnde] at h
  | starte _ => simp only [istEnde] at h
  | baueArray _ _ _ => simp only [istEnde] at h
  | liesArray _ _ _ => simp only [istEnde] at h
  | baueTupel _ _ => simp only [istEnde] at h
  | liesTupelfeld _ _ _ => simp only [istEnde] at h
  | bindeTupel _ _ _ => simp only [istEnde] at h
  | definiereRecord _ _ _ => simp only [istEnde] at h
  | baueRecord _ _ _ _ _ => simp only [istEnde] at h
  | liesRecordFeld _ _ _ _ _ => simp only [istEnde] at h
  | setzeRecordFeld _ _ _ _ _ _ => simp only [istEnde] at h
  | definiereVariante _ _ _ => simp only [istEnde] at h
  | baueVariante _ _ _ _ _ => simp only [istEnde] at h
  | waehleVariante _ _ _ _ _ => simp only [istEnde] at h
  | textLiteral _ _ => simp only [istEnde] at h
  | textConcat _ _ _ => simp only [istEnde] at h
  | textIndex _ _ => simp only [istEnde] at h
  | substring _ _ => simp only [istEnde] at h
  | textLength _ _ => simp only [istEnde] at h
  | definiereTraeger _ _ _ _ => simp only [istEnde] at h
  | optionIstBesetzt _ _ => simp only [istEnde] at h
  | definiereEffektgruppe _ => simp only [istEnde] at h
  | waehleUmgebung _ _ _ => simp only [istEnde] at h
  | bindeRegion _ _ => simp only [istEnde] at h
  | zugriff _ => simp only [istEnde] at h
  | faden _ => simp only [istEnde] at h
  | aussen _ => simp only [istEnde] at h
  | maskiere _ _ => simp only [istEnde] at h
  | prioritaet _ => simp only [istEnde] at h
  | sendeUnterbrechung _ _ => simp only [istEnde] at h
  | leiteLeitung _ _ _ => simp only [istEnde] at h
  | emit _ _ => simp only [istEnde] at h
  | release _ _ _ _ _ => simp only [istEnde] at h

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
  | springeWenn _ _ _ => simp only [geradlinig] at hlin
  | zuweisen _ _ _ => rfl
  | zurueck _ _ => simp only [istRueckkehr] at hret
  | springe _ => simp only [geradlinig] at hlin
  | blockEnde _ => rfl
  | bindeWert _ _ _ => rfl
  | definiere _ _ _ _ _ _ _ _ => simp only [geradlinig] at hlin
  | rufe name args bind => exact False.elim (hruf name args bind rfl)
  | rueckVoid => simp only [istRueckkehr] at hret
  | pruefeMass _ => simp only [geradlinig] at hlin
  | setzePasszahl _ _ => simp only [geradlinig] at hlin
  | whileTest _ _ _ => simp only [geradlinig] at hlin
  | forAnfang _ _ _ _ _ => simp only [geradlinig] at hlin
  | forTest _ _ => simp only [geradlinig] at hlin
  | forNaechster _ _ => simp only [geradlinig] at hlin
  | zurueckSprung _ => simp only [geradlinig] at hlin
  | starte _ => simp only [geradlinig] at hlin
  | ende => simp only [geradlinig] at hlin
  | baueArray _ _ _ => simp only [geradlinig] at hlin
  | liesArray _ _ _ => simp only [geradlinig] at hlin
  | baueTupel _ _ => simp only [geradlinig] at hlin
  | liesTupelfeld _ _ _ => simp only [geradlinig] at hlin
  | bindeTupel _ _ _ => simp only [geradlinig] at hlin
  | definiereRecord _ _ _ => simp only [geradlinig] at hlin
  | baueRecord _ _ _ _ _ => simp only [geradlinig] at hlin
  | liesRecordFeld _ _ _ _ _ => simp only [geradlinig] at hlin
  | setzeRecordFeld _ _ _ _ _ _ => simp only [geradlinig] at hlin
  | definiereVariante _ _ _ => simp only [geradlinig] at hlin
  | baueVariante _ _ _ _ _ => simp only [geradlinig] at hlin
  | waehleVariante _ _ _ _ _ => simp only [geradlinig] at hlin
  | textLiteral _ _ => simp only [geradlinig] at hlin
  | textConcat _ _ _ => simp only [geradlinig] at hlin
  | textIndex _ _ => simp only [geradlinig] at hlin
  | substring _ _ => simp only [geradlinig] at hlin
  | textLength _ _ => simp only [geradlinig] at hlin
  | definiereTraeger _ _ _ _ => simp only [geradlinig] at hlin
  | optionIstBesetzt _ _ => simp only [geradlinig] at hlin
  | definiereEffektgruppe _ => simp only [geradlinig] at hlin
  | waehleUmgebung _ _ _ => simp only [geradlinig] at hlin
  | bindeRegion _ _ => simp only [geradlinig] at hlin
  | zugriff _ => simp only [geradlinig] at hlin
  | faden _ => simp only [geradlinig] at hlin
  | aussen _ => simp only [geradlinig] at hlin
  | maskiere _ _ => simp only [geradlinig] at hlin
  | prioritaet _ => simp only [geradlinig] at hlin
  | sendeUnterbrechung _ _ => simp only [geradlinig] at hlin
  | leiteLeitung _ _ _ => simp only [geradlinig] at hlin
  | emit _ _ => simp only [geradlinig] at hlin
  | release _ _ _ _ _ => simp only [geradlinig] at hlin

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
  | springeWenn _ _ _ => simp only [geradlinig] at hlin
  | zuweisen _ _ _ => rfl
  | zurueck _ _ => simp only [istRueckkehr] at hret
  | springe _ => simp only [geradlinig] at hlin
  | blockEnde _ => rfl
  | bindeWert _ _ _ => rfl
  | definiere _ _ _ _ _ _ _ _ => simp only [geradlinig] at hlin
  | rufe name args bind => exact False.elim (hruf name args bind rfl)
  | rueckVoid => simp only [istRueckkehr] at hret
  | pruefeMass _ => simp only [geradlinig] at hlin
  | setzePasszahl _ _ => simp only [geradlinig] at hlin
  | whileTest _ _ _ => simp only [geradlinig] at hlin
  | forAnfang _ _ _ _ _ => simp only [geradlinig] at hlin
  | forTest _ _ => simp only [geradlinig] at hlin
  | forNaechster _ _ => simp only [geradlinig] at hlin
  | zurueckSprung _ => simp only [geradlinig] at hlin
  | starte _ => simp only [geradlinig] at hlin
  | ende => simp only [geradlinig] at hlin
  | baueArray _ _ _ => simp only [geradlinig] at hlin
  | liesArray _ _ _ => simp only [geradlinig] at hlin
  | baueTupel _ _ => simp only [geradlinig] at hlin
  | liesTupelfeld _ _ _ => simp only [geradlinig] at hlin
  | bindeTupel _ _ _ => simp only [geradlinig] at hlin
  | definiereRecord _ _ _ => simp only [geradlinig] at hlin
  | baueRecord _ _ _ _ _ => simp only [geradlinig] at hlin
  | liesRecordFeld _ _ _ _ _ => simp only [geradlinig] at hlin
  | setzeRecordFeld _ _ _ _ _ _ => simp only [geradlinig] at hlin
  | definiereVariante _ _ _ => simp only [geradlinig] at hlin
  | baueVariante _ _ _ _ _ => simp only [geradlinig] at hlin
  | waehleVariante _ _ _ _ _ => simp only [geradlinig] at hlin
  | textLiteral _ _ => simp only [geradlinig] at hlin
  | textConcat _ _ _ => simp only [geradlinig] at hlin
  | textIndex _ _ => simp only [geradlinig] at hlin
  | substring _ _ => simp only [geradlinig] at hlin
  | textLength _ _ => simp only [geradlinig] at hlin
  | definiereTraeger _ _ _ _ => simp only [geradlinig] at hlin
  | optionIstBesetzt _ _ => simp only [geradlinig] at hlin
  | definiereEffektgruppe _ => simp only [geradlinig] at hlin
  | waehleUmgebung _ _ _ => simp only [geradlinig] at hlin
  | bindeRegion _ _ => simp only [geradlinig] at hlin
  | zugriff _ => simp only [geradlinig] at hlin
  | faden _ => simp only [geradlinig] at hlin
  | aussen _ => simp only [geradlinig] at hlin
  | maskiere _ _ => simp only [geradlinig] at hlin
  | prioritaet _ => simp only [geradlinig] at hlin
  | sendeUnterbrechung _ _ => simp only [geradlinig] at hlin
  | leiteLeitung _ _ _ => simp only [geradlinig] at hlin
  | emit _ _ => simp only [geradlinig] at hlin
  | release _ _ _ _ _ => simp only [geradlinig] at hlin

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
  | springeWenn _ _ _ => simp only [geradlinig] at hlin
  | zuweisen _ _ _ => rfl
  | zurueck _ _ => simp only [istRueckkehr] at hret
  | springe _ => simp only [geradlinig] at hlin
  | blockEnde _ => rfl
  | bindeWert _ _ _ => rfl
  | definiere _ _ _ _ _ _ _ _ => simp only [geradlinig] at hlin
  | rufe name args bind => exact False.elim (hruf name args bind rfl)
  | rueckVoid => simp only [istRueckkehr] at hret
  | pruefeMass _ => simp only [geradlinig] at hlin
  | setzePasszahl _ _ => simp only [geradlinig] at hlin
  | whileTest _ _ _ => simp only [geradlinig] at hlin
  | forAnfang _ _ _ _ _ => simp only [geradlinig] at hlin
  | forTest _ _ => simp only [geradlinig] at hlin
  | forNaechster _ _ => simp only [geradlinig] at hlin
  | zurueckSprung _ => simp only [geradlinig] at hlin
  | starte _ => simp only [geradlinig] at hlin
  | ende => simp only [geradlinig] at hlin
  | baueArray _ _ _ => simp only [geradlinig] at hlin
  | liesArray _ _ _ => simp only [geradlinig] at hlin
  | baueTupel _ _ => simp only [geradlinig] at hlin
  | liesTupelfeld _ _ _ => simp only [geradlinig] at hlin
  | bindeTupel _ _ _ => simp only [geradlinig] at hlin
  | definiereRecord _ _ _ => simp only [geradlinig] at hlin
  | baueRecord _ _ _ _ _ => simp only [geradlinig] at hlin
  | liesRecordFeld _ _ _ _ _ => simp only [geradlinig] at hlin
  | setzeRecordFeld _ _ _ _ _ _ => simp only [geradlinig] at hlin
  | definiereVariante _ _ _ => simp only [geradlinig] at hlin
  | baueVariante _ _ _ _ _ => simp only [geradlinig] at hlin
  | waehleVariante _ _ _ _ _ => simp only [geradlinig] at hlin
  | textLiteral _ _ => simp only [geradlinig] at hlin
  | textConcat _ _ _ => simp only [geradlinig] at hlin
  | textIndex _ _ => simp only [geradlinig] at hlin
  | substring _ _ => simp only [geradlinig] at hlin
  | textLength _ _ => simp only [geradlinig] at hlin
  | definiereTraeger _ _ _ _ => simp only [geradlinig] at hlin
  | optionIstBesetzt _ _ => simp only [geradlinig] at hlin
  | definiereEffektgruppe _ => simp only [geradlinig] at hlin
  | waehleUmgebung _ _ _ => simp only [geradlinig] at hlin
  | bindeRegion _ _ => simp only [geradlinig] at hlin
  | zugriff _ => simp only [geradlinig] at hlin
  | faden _ => simp only [geradlinig] at hlin
  | aussen _ => simp only [geradlinig] at hlin
  | maskiere _ _ => simp only [geradlinig] at hlin
  | prioritaet _ => simp only [geradlinig] at hlin
  | sendeUnterbrechung _ _ => simp only [geradlinig] at hlin
  | leiteLeitung _ _ _ => simp only [geradlinig] at hlin
  | emit _ _ => simp only [geradlinig] at hlin
  | release _ _ _ _ _ => simp only [geradlinig] at hlin

end Gabbro.Core.Annahme.Klausel.Wirkung
