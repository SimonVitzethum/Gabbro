module

public import Core.Annahme.Klausel.Wirkung.Aufruf
public import Core.Annahme.Klausel.Wirkung.Formen
public import Core.Annahme.Klausel.Wirkung.Geradlinig
public import Core.Annahme.Klausel.Wirkung.Struktur
public import Core.Ast.LowLevel.Admission

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Wirkung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

/-- The contract of one function: all nine effect clauses in elaborated form.
    Class indices name effect classes, resources and interfaces are strings,
    costs and limits are natural numbers, exits name the return channels,
    `part` names the placement section and `arch` lists the admitted targets. -/
structure Vertrag9 where
  effs : List Nat
  refs : List String
  moves : Option (String × String)
  cost : Nat
  limit : Nat
  quits : List String
  load : List String
  part : String
  arch : List Katalog.Plattform

/-- A program with its function contracts: elaborated code with one contract
    per function. The checker decides every clause from this bundle. -/
structure Programm9 where
  code : List Befehl
  vertraege : List (Identifier × Vertrag9)

/-- The contract declared for `f`, if any. A function without a contract is
    refused by every clause checker. -/
def vertragVon (p : Programm9) (f : Identifier) : Option Vertrag9 :=
  (p.vertraege.find? (fun e => decide (e.1.val = f.val))).map (·.2)

/-- The class index of an effect class: the constructor tag. The checker
    compares indices, so no decidable equality on the class is needed. -/
def klassenIndex : Wirkungsklasse → Nat
  | .lokal => 0
  | .ruf => 1
  | .lesen m1 => 2
  | .schreiben m1 => 3
  | .rmw m1 => 4
  | .zaun m1 => 5
  | .sperre a1 => 6
  | .frage => 7
  | .starte => 8
  | .beende => 9
  | .verbinde => 10
  | .wechsle => 11
  | .verbrauche => 12
  | .maskiere => 13
  | .prioritaet => 14
  | .sendeUnterbrechung => 15
  | .leiteLeitung => 16

/-- `effs E`: every step of the call has its class index in `E`. -/
def pruefeEffs (p : Programm9) (f : Identifier) : Bool :=
  match vertragVon p f with
  | none => false
  | some v => p.code.all fun b => decide ((klassenIndex b.klasse) ∈ v.effs)

theorem pruefeEffs_sound (p : Programm9) (f : Identifier) (v : Vertrag9)
    (hvertrag : vertragVon p f = some v) (hok : pruefeEffs p f = true)
    {b : Befehl} (hmem : b ∈ p.code) : klassenIndex b.klasse ∈ v.effs := by
  simp only [pruefeEffs, hvertrag] at hok
  have hall := (List.all_eq_true.mp hok) b hmem
  have hall := decide_eq_true_eq.mp hall
  exact hall

/-- The resources an instruction touches: memory, outside, threads, regions
    and outputs. Pure frame instructions touch nothing. -/
def befehlRessourcen : Befehl → List String
  | .literal v1 v2 => []
  | .binaer v1 v2 => []
  | .binden v1 v2 => []
  | .wahrheitswert v1 v2 => []
  | .lesen v1 v2 => []
  | .negativ v1 v2 => []
  | .negieren v1 => []
  | .verneinen v1 => []
  | .teilen v1 => []
  | .vergleichen v1 v2 => []
  | .springeWenn v1 v2 v3 => []
  | .zuweisen v1 v2 v3 => []
  | .zurueck v1 v2 => []
  | .springe v1 => []
  | .blockEnde v1 => []
  | .bindeWert v1 v2 v3 => []
  | .definiere v1 v2 v3 v4 v5 v6 v7 v8 => []
  | .rufe v1 v2 v3 => []
  | .rueckVoid => []
  | .pruefeMass v1 => []
  | .setzePasszahl v1 v2 => []
  | .whileTest v1 v2 v3 => []
  | .forAnfang v1 v2 v3 v4 v5 v6 => []
  | .forTest v1 v2 => []
  | .forNaechster v1 v2 => []
  | .zurueckSprung v1 => []
  | .starte v1 => []
  | .ende => []
  | .baueArray v1 v2 v3 => []
  | .liesArray v1 v2 v3 => []
  | .baueTupel v1 v2 => []
  | .liesTupelfeld v1 v2 v3 => []
  | .bindeTupel v1 v2 v3 => []
  | .definiereRecord v1 v2 v3 => []
  | .baueRecord v1 v2 v3 v4 v5 => []
  | .liesRecordFeld v1 v2 v3 v4 v5 => []
  | .setzeRecordFeld v1 v2 v3 v4 v5 v6 => []
  | .definiereVariante v1 v2 v3 => []
  | .baueVariante v1 v2 v3 v4 v5 => []
  | .waehleVariante v1 v2 v3 v4 v5 => []
  | .textLiteral v1 v2 => []
  | .textConcat v1 v2 v3 => []
  | .textIndex v1 v2 => []
  | .substring v1 v2 => []
  | .textLength v1 v2 => []
  | .definiereTraeger v1 v2 v3 v4 => []
  | .optionIstBesetzt v1 v2 => []
  | .definiereEffektgruppe v1 => []
  | .waehleUmgebung v1 v2 v3 => []
  | .bindeRegion v1 v2 => ["region"]
  | .zugriff v1 => ["speicher"]
  | .faden v1 => ["faden"]
  | .aussen v1 => ["aussen"]
  | .maskiere v1 v2 => []
  | .prioritaet v1 => []
  | .sendeUnterbrechung v1 v2 => []
  | .leiteLeitung v1 v2 v3 => []
  | .emit v1 v2 => ["ausgabe"]
  | .release v1 v2 v3 v4 v5 => ["ausgabe"]

/-- An instruction that can hand authority over: thread lifecycle and outside
    steps. Everything else only touches the acting frame. -/
def uebertraegt : Befehl → Bool
  | .faden v1 => true
  | .aussen v1 => true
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
  | .maskiere v1 v2 => false
  | .prioritaet v1 => false
  | .sendeUnterbrechung v1 v2 => false
  | .leiteLeitung v1 v2 v3 => false
  | .emit v1 v2 => false
  | .release v1 v2 v3 v4 v5 => false

/-- `refs R`: every memory or authority access of the call stays inside `R`. -/
def pruefeRefs (p : Programm9) (f : Identifier) : Bool :=
  match vertragVon p f with
  | none => false
  | some v =>
      p.code.all fun b => (befehlRessourcen b).all fun r => decide (r ∈ v.refs)

theorem pruefeRefs_sound (p : Programm9) (f : Identifier) (v : Vertrag9)
    (hvertrag : vertragVon p f = some v) (hok : pruefeRefs p f = true)
    {b : Befehl} (hmem : b ∈ p.code) :
    ∀ r ∈ befehlRessourcen b, r ∈ v.refs := by
  simp only [pruefeRefs, hvertrag] at hok
  have hall := (List.all_eq_true.mp hok) b hmem
  intro r hr
  have hall2 := (List.all_eq_true.mp hall) r hr
  exact decide_eq_true_eq.mp hall2

/-- Without `moves` the function hands no authority of the caller away: no
    transferring step occurs in the call. -/
def pruefeMovesWeg (p : Programm9) (f : Identifier) : Bool :=
  match vertragVon p f with
  | none => false
  | some v =>
      match v.moves with
      | some ign => false
      | none => p.code.all fun b => decide (uebertraegt b = false)

theorem pruefeMovesWeg_sound (p : Programm9) (f : Identifier) (v : Vertrag9)
    (hvertrag : vertragVon p f = some v) (hmoves : v.moves = none)
    (hok : pruefeMovesWeg p f = true)
    {b : Befehl} (hmem : b ∈ p.code) : uebertraegt b = false := by
  simp only [pruefeMovesWeg, hvertrag, hmoves] at hok
  have hall := (List.all_eq_true.mp hok) b hmem
  have hall := decide_eq_true_eq.mp hall
  exact hall

/-- With `moves` the handover is realised in the body: a transferring step is
    present. The booking-level postcondition needs call-level handover
    machinery the model does not carry (see the negation statement). -/
def pruefeMovesVorhanden (p : Programm9) (f : Identifier) : Bool :=
  match vertragVon p f with
  | none => false
  | some v =>
      match v.moves with
      | none => false
      | some ign => p.code.any uebertraegt

/-- The defined function names of flat code. -/
def definierteNamen (code : List Befehl) : List (List Char) :=
  code.filterMap Befehl.funktionsname

/-- Every call and start target of flat code. -/
def rufZieleAlle (code : List Befehl) : List Identifier :=
  code.flatMap fun b => (rufName b).toList ++ (starteName b).toList

/-- `load M`: every call goes to a defined function or a declared interface. -/
def pruefeLoad (p : Programm9) (f : Identifier) : Bool :=
  match vertragVon p f with
  | none => false
  | some v =>
      let definiert := definierteNamen p.code
      (rufZieleAlle p.code).all fun z =>
        decide (z.val ∈ definiert) || decide (String.mk z.val ∈ v.load)

theorem pruefeLoad_sound (p : Programm9) (f : Identifier) (v : Vertrag9)
    (hvertrag : vertragVon p f = some v) (hok : pruefeLoad p f = true)
    {z : Identifier} (hmem : z ∈ rufZieleAlle p.code) :
    z.val ∈ definierteNamen p.code ∨ String.mk z.val ∈ v.load := by
  simp only [pruefeLoad, hvertrag] at hok
  have hall := (List.all_eq_true.mp hok) z hmem
  simp only [Bool.or_eq_true] at hall
  rcases hall with hall | hall
  · exact Or.inl (decide_eq_true_eq.mp hall)
  · exact Or.inr (decide_eq_true_eq.mp hall)

/-- The placement section of a name: `code` is the whole image range, every
    other name is empty. The loader placement itself is open work. -/
def abschnittVonName (s : String) : Nat × Nat :=
  if s == "code" then (0, 65536) else (0, 0)

/-- `part s`: the code lies in section `s`, and only code of that section. -/
def pruefePart (p : Programm9) (f : Identifier) : Bool :=
  match vertragVon p f with
  | none => false
  | some v =>
      let (lo, hi) := abschnittVonName v.part
      decide (p.code.length ≤ hi - lo)

theorem pruefePart_sound (p : Programm9) (f : Identifier) (v : Vertrag9)
    (hvertrag : vertragVon p f = some v) (hok : pruefePart p f = true) :
    p.code.length ≤ (abschnittVonName v.part).2 - (abschnittVonName v.part).1 := by
  simp only [pruefePart, hvertrag] at hok
  cases hsec : abschnittVonName v.part with
  | mk lo hi =>
      simp only [hsec] at hok ⊢
      exact decide_eq_true_eq.mp hok

/-- `arch A`: the unit is refused for every target row outside `A`. -/
def pruefeArch (p : Programm9) (f : Identifier) (P : Katalog.Plattform) : Bool :=
  match vertragVon p f with
  | none => false
  | some v =>
      decide (P ∈ v.arch) && p.code.all (Befehl.platformAllowed P)

theorem pruefeArch_sound (p : Programm9) (f : Identifier) (P : Katalog.Plattform)
    (v : Vertrag9) (hvertrag : vertragVon p f = some v)
    (hok : pruefeArch p f P = true) :
    P ∈ v.arch ∧ ∀ b ∈ p.code, Befehl.platformAllowed P b = true := by
  simp only [pruefeArch, hvertrag, Bool.and_eq_true] at hok
  obtain ⟨hmem, hall⟩ := hok
  refine ⟨decide_eq_true_eq.mp hmem, fun b hb => ?_⟩
  exact List.all_eq_true.mp hall b hb

/-- The static `ruf` argument check: target defined, arities and types fit and
    the result binding matches. Calls with effects always pass the effect leg
    (`Rufstelle.passt` with `call.effects = none`). -/
def rufPasstStatisch (code : List Befehl) : Identifier → List (Ty .value) →
    Option (Ty .value) → Bool
  | target, args, bind =>
      match code.find? (fun b => match defDatenVoll b with
        | some entry => decide (entry.1.val = target.val)
        | none => false) with
      | none => false
      | some defn =>
          match defDatenVoll defn with
          | none => false
          | some entry =>
              decide (args.length = entry.2.1.length) &&
                (args.zip entry.2.1).all (fun pair => tyFits pair.1 pair.2) &&
                (match bind with
                  | none => true
                  | some written =>
                      match entry.2.2 with
                      | some declared => tyFits declared written
                      | none => false)

/-- Every call site of every parsed body passes the static argument check. -/
def alleRufePassen (code : List Befehl) : Bool :=
  match parseStruktur code 0 (code.length + 1) with
  | none => false
  | some tab =>
      tab.all fun e =>
        ((koerperVon code e.1).all fun b => match rufDaten b with
          | some call => rufPasstStatisch code call.1 call.2.1 call.2.2
          | none => true)

/-- The shared structural discipline: parsed layout, straight bodies ending in
    return, one call level (leaves call-free, entry never self-recursive),
    unique definition names. Every behavioural bound builds on it. -/
def strukturGeprueft (code : List Befehl) : Bool :=
  match starteZiel code with
  | none => false
  | some haupt =>
      match parseStruktur code 0 (code.length + 1) with
      | none => false
      | some tab =>
          tab.all (fun e => ((koerperVon code e.1).all geradlinig)) &&
          endetMitRueckkehr code && blaetterRein code haupt &&
          hauptNichtSelbst code haupt && eindeutigeNamen code

/-- `cost c`: the structural discipline with well-typed calls and a static
    one-level call cost within `c`: the call's own static cost plus one step
    for a possible refusing call or start. Crash-free intervals; crash-robust
    accounting is open work. -/
def pruefeCost (p : Programm9) (f : Identifier) : Bool :=
  match vertragVon p f with
  | none => false
  | some v =>
      strukturGeprueft p.code && alleRufePassen p.code &&
        decide (kostenEinfach p.code f + 1 ≤ v.cost)

/-- `limit m`: the structural discipline with an entry budget discharging the
    two additional frames of the one call level. -/
def pruefeLimit (p : Programm9) (f : Identifier) (eintrittTiefe eintrittRegionen : Nat) : Bool :=
  match vertragVon p f with
  | none => false
  | some v =>
      strukturGeprueft p.code &&
        decide (eintrittTiefe + eintrittRegionen + 2 ≤ v.limit)

/-- `quits Q`: the structural discipline with a normal return and an abort
    among the admitted exits. A refusing call or start ends the call through
    the abort exit, which the checker therefore requires in `Q`. -/
def pruefeQuits (p : Programm9) (f : Identifier) : Bool :=
  match vertragVon p f with
  | none => false
  | some v =>
      strukturGeprueft p.code &&
        decide ("return" ∈ v.quits) && decide ("abort" ∈ v.quits)

end Gabbro.Core.Annahme.Klausel.Wirkung
