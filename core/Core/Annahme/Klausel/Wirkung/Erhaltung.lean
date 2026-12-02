module

public import Core.Annahme.Klausel.Wirkung.GutErhaltung
public import Core.Annahme.Klausel.Wirkung.Invarianten
public import Core.Annahme.Klausel.Wirkung.Struktur
public import Core.Annahme.Klausel.Wirkung.FormenBeweise

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Wirkung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

/-- A call preserves the recorded function table: it either halts or steps
    its frame without touching the definitions. -/
theorem rahmen_ruf_funktionen (frame : Rahmen) (name : Identifier)
    (sources : List (Ty .value)) (bind : Option (Ty .value)) :
    (frame.ruf name sources bind).funktionen = frame.funktionen := by
  simp only [Rahmen.ruf]
  cases hfind : Funktion.finde frame.funktionen name with
  | none =>
      dsimp only
      rfl
  | some callee =>
      dsimp only
      cases hargs : frame.rufArgumente 0 sources callee.parameter with
      | none =>
          dsimp only
          rfl
      | some args =>
          dsimp only
          cases hbind : bind with
          | none =>
              dsimp only
              by_cases hrek : ((⟨frame.pc + 1, frame.temp, frame.lokale, frame.zaehler, frame.obergrenzen, frame.funktion, frame.mass, none⟩ : Fortsetzung) :: frame.fortsetzungen).any
                (fun k => (k.funktion.map Subtype.val) == some name.val) && !callee.misstAbstieg
              · simp only [hrek, ite_true]
                rfl
              · simp only [hrek, ite_false]
                rfl
          | some target =>
              dsimp only
              cases hres : callee.result with
              | none =>
                  dsimp only
                  rfl
              | some declared =>
                  dsimp only
                  by_cases hfit : tyFits declared target
                  · simp only [hfit, ite_true]
                    by_cases hrek : ((⟨frame.pc + 1, frame.temp, frame.lokale, frame.zaehler, frame.obergrenzen, frame.funktion, frame.mass, some target⟩ : Fortsetzung) :: frame.fortsetzungen).any
                      (fun k => (k.funktion.map Subtype.val) == some name.val) && !callee.misstAbstieg
                    · simp only [hrek, ite_true]
                      rfl
                    · simp only [hrek, ite_false]
                      rfl
                  · simp only [hfit, Bool.not_true, ite_false]
                    rfl

/-- A return preserves the recorded function table: it pops or completes
    without touching the definitions. -/
theorem rahmen_rueckkehr_funktionen (frame : Rahmen) (result : Option Dynamisch) :
    (frame.rueckkehr result).funktionen = frame.funktionen := by
  simp only [Rahmen.rueckkehr]
  cases hstack : frame.fortsetzungen with
  | nil =>
      dsimp only
  | cons k stack =>
      dsimp only

/-- Straight-line evaluation preserves the recorded function table: data
    instructions are record updates, calls and returns go through the
    table-preserving frame operations. -/
theorem auswerten_funktionen {b : Befehl} {frame : Rahmen} {live : Nat → Bool}
    (h : geradlinig b = true) :
    (b.auswerten frame live).funktionen = frame.funktionen := by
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
      rw [show geradlinig (Befehl.springeWenn v1 v2 v3) = false from rfl] at h; cases h
  | zuweisen v1 v2 v3 => rfl
  | zurueck v1 v2 => exact rahmen_rueckkehr_funktionen frame _
  | springe v1 =>
      rw [show geradlinig (Befehl.springe v1) = false from rfl] at h; cases h
  | blockEnde v1 => rfl
  | bindeWert v1 v2 v3 => rfl
  | definiere v1 v2 v3 v4 v5 v6 v7 v8 =>
      rw [show geradlinig (Befehl.definiere v1 v2 v3 v4 v5 v6 v7 v8) = false from rfl] at h; cases h
  | rufe v1 v2 v3 => exact rahmen_ruf_funktionen frame v1 v2 v3
  | rueckVoid => exact rahmen_rueckkehr_funktionen frame _
  | pruefeMass v1 =>
      rw [show geradlinig (Befehl.pruefeMass v1) = false from rfl] at h; cases h
  | setzePasszahl v1 v2 =>
      rw [show geradlinig (Befehl.setzePasszahl v1 v2) = false from rfl] at h; cases h
  | whileTest v1 v2 v3 =>
      rw [show geradlinig (Befehl.whileTest v1 v2 v3) = false from rfl] at h; cases h
  | forAnfang v1 v2 v3 v4 v5 v6 =>
      rw [show geradlinig (Befehl.forAnfang v1 v2 v3 v4 v5 v6) = false from rfl] at h; cases h
  | forTest v1 v2 =>
      rw [show geradlinig (Befehl.forTest v1 v2) = false from rfl] at h; cases h
  | forNaechster v1 v2 =>
      rw [show geradlinig (Befehl.forNaechster v1 v2) = false from rfl] at h; cases h
  | zurueckSprung v1 =>
      rw [show geradlinig (Befehl.zurueckSprung v1) = false from rfl] at h; cases h
  | starte v1 =>
      rw [show geradlinig (Befehl.starte v1) = false from rfl] at h; cases h
  | ende =>
      rw [show geradlinig (Befehl.ende) = false from rfl] at h; cases h
  | baueArray v1 v2 v3 =>
      rw [show geradlinig (Befehl.baueArray v1 v2 v3) = false from rfl] at h; cases h
  | liesArray v1 v2 v3 =>
      rw [show geradlinig (Befehl.liesArray v1 v2 v3) = false from rfl] at h; cases h
  | baueTupel v1 v2 =>
      rw [show geradlinig (Befehl.baueTupel v1 v2) = false from rfl] at h; cases h
  | liesTupelfeld v1 v2 v3 =>
      rw [show geradlinig (Befehl.liesTupelfeld v1 v2 v3) = false from rfl] at h; cases h
  | bindeTupel v1 v2 v3 =>
      rw [show geradlinig (Befehl.bindeTupel v1 v2 v3) = false from rfl] at h; cases h
  | definiereRecord v1 v2 v3 =>
      rw [show geradlinig (Befehl.definiereRecord v1 v2 v3) = false from rfl] at h; cases h
  | baueRecord v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.baueRecord v1 v2 v3 v4 v5) = false from rfl] at h; cases h
  | liesRecordFeld v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.liesRecordFeld v1 v2 v3 v4 v5) = false from rfl] at h; cases h
  | setzeRecordFeld v1 v2 v3 v4 v5 v6 =>
      rw [show geradlinig (Befehl.setzeRecordFeld v1 v2 v3 v4 v5 v6) = false from rfl] at h; cases h
  | definiereVariante v1 v2 v3 =>
      rw [show geradlinig (Befehl.definiereVariante v1 v2 v3) = false from rfl] at h; cases h
  | baueVariante v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.baueVariante v1 v2 v3 v4 v5) = false from rfl] at h; cases h
  | waehleVariante v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.waehleVariante v1 v2 v3 v4 v5) = false from rfl] at h; cases h
  | textLiteral v1 v2 =>
      rw [show geradlinig (Befehl.textLiteral v1 v2) = false from rfl] at h; cases h
  | textConcat v1 v2 v3 =>
      rw [show geradlinig (Befehl.textConcat v1 v2 v3) = false from rfl] at h; cases h
  | textIndex v1 v2 =>
      rw [show geradlinig (Befehl.textIndex v1 v2) = false from rfl] at h; cases h
  | substring v1 v2 =>
      rw [show geradlinig (Befehl.substring v1 v2) = false from rfl] at h; cases h
  | textLength v1 v2 =>
      rw [show geradlinig (Befehl.textLength v1 v2) = false from rfl] at h; cases h
  | definiereTraeger v1 v2 v3 v4 =>
      rw [show geradlinig (Befehl.definiereTraeger v1 v2 v3 v4) = false from rfl] at h; cases h
  | optionIstBesetzt v1 v2 =>
      rw [show geradlinig (Befehl.optionIstBesetzt v1 v2) = false from rfl] at h; cases h
  | definiereEffektgruppe v1 =>
      rw [show geradlinig (Befehl.definiereEffektgruppe v1) = false from rfl] at h; cases h
  | waehleUmgebung v1 v2 v3 =>
      rw [show geradlinig (Befehl.waehleUmgebung v1 v2 v3) = false from rfl] at h; cases h
  | bindeRegion v1 v2 =>
      rw [show geradlinig (Befehl.bindeRegion v1 v2) = false from rfl] at h; cases h
  | zugriff v1 =>
      rw [show geradlinig (Befehl.zugriff v1) = false from rfl] at h; cases h
  | faden v1 =>
      rw [show geradlinig (Befehl.faden v1) = false from rfl] at h; cases h
  | aussen v1 =>
      rw [show geradlinig (Befehl.aussen v1) = false from rfl] at h; cases h
  | maskiere v1 v2 =>
      rw [show geradlinig (Befehl.maskiere v1 v2) = false from rfl] at h; cases h
  | prioritaet v1 =>
      rw [show geradlinig (Befehl.prioritaet v1) = false from rfl] at h; cases h
  | sendeUnterbrechung v1 v2 =>
      rw [show geradlinig (Befehl.sendeUnterbrechung v1 v2) = false from rfl] at h; cases h
  | leiteLeitung v1 v2 v3 =>
      rw [show geradlinig (Befehl.leiteLeitung v1 v2 v3) = false from rfl] at h; cases h
  | emit v1 v2 =>
      rw [show geradlinig (Befehl.emit v1 v2) = false from rfl] at h; cases h
  | release v1 v2 v3 v4 v5 =>
      rw [show geradlinig (Befehl.release v1 v2 v3 v4 v5) = false from rfl] at h; cases h

/-- Every recorded definition resolves to a parsed table entry: names match
    and the recorded address is the parsed body start. The loader registers
    nothing, so the empty table holds; a definition step appends its parsed
    entry. -/
def FunktionenGut (tab : List (Identifier × Nat × Nat))
    (funktionen : List Funktion) : Prop :=
  ∀ f ∈ funktionen, ∃ start len, (f.name, start, len) ∈ tab ∧ f.adresse = start

theorem funktionenGut_nil (tab : List (Identifier × Nat × Nat)) :
    FunktionenGut tab [] := by
  intro f hmem
  cases hmem

/-- Top-level frames stay on the parsed path: the position still parses (so a
    definition there appends its parsed entry) or it is the final end. The
    function table matches the parsed table throughout. -/
def BesuchtGut (code : List Befehl) (tab : List (Identifier × Nat × Nat))
    (frame : Rahmen) : Prop :=
  frame.funktion = none →
    FunktionenGut tab frame.funktionen ∧
    ((∃ fuel rest, parseStruktur code frame.pc fuel = some rest ∧
      ∀ e ∈ rest, e ∈ tab) ∨
      code[frame.pc]? = some .ende)

/-- A definition step appends its parsed entry and stays on the parsed path:
    the parser consumes the head entry and continues after the skip. -/
theorem besucht_definiere {code : List Befehl} {tab : List (Identifier × Nat × Nat)}
    {frame : Rahmen}
    (hgut : BesuchtGut code tab frame)
    (hfn : frame.funktion = none)
    {name : Identifier} {params : List (Ty .value)} {result : Option (Ty .value)}
    {globale skip : Nat} {misstAbstieg : Bool}
    {calls : List Rufstelle} {effects : Option (List CarrierEffect)}
    (hpc : code[frame.pc]? =
      some (.definiere name params result globale skip misstAbstieg calls effects)) :
    FunktionenGut tab ((⟨name, frame.pc + 1, params, result, globale, misstAbstieg,
      calls, effects⟩ : Funktion) :: frame.funktionen) ∧
    (∃ fuel rest, parseStruktur code (frame.pc + skip) fuel = some rest ∧
      ∀ e ∈ rest, e ∈ tab) := by
  obtain ⟨hfgut, hbesucht⟩ := hgut hfn
  have hne : code[frame.pc]? ≠ none := by
    rw [hpc]
    exact Option.some_ne_none _
  rcases hbesucht with ⟨fuel, rest, hrest, hsub⟩ | hende
  · cases fuel with
    | zero =>
        simp only [parseStruktur] at hrest
        rw [if_neg hne] at hrest
        cases hrest
    | succ fuel =>
        simp only [parseStruktur, hpc, defDaten] at hrest
        cases htail : parseStruktur code (frame.pc + skip) fuel with
        | none =>
            simp only [htail, Option.map_none] at hrest
            cases hrest
        | some rest' =>
            simp only [htail, Option.map_some] at hrest
            have hcons : (name, frame.pc + 1, skip - 1) :: rest' = rest :=
              Option.some.inj hrest
            have hmem : (name, frame.pc + 1, skip - 1) ∈ rest := by
              rw [← hcons]
              exact List.mem_cons.mpr (Or.inl rfl)
            have htab : (name, frame.pc + 1, skip - 1) ∈ tab := hsub _ hmem
            refine ⟨?_, fuel, rest', htail, ?_⟩
            · intro f hmem2
              rcases List.mem_cons.mp hmem2 with rfl | hmem2
              · exact ⟨frame.pc + 1, skip - 1, htab, rfl⟩
              · exact hfgut f hmem2
            · intro e hmem2
              have hmem3 : e ∈ rest := by
                rw [← hcons]
                exact List.mem_cons.mpr (Or.inr hmem2)
              exact hsub e hmem3
  · rw [hende] at hpc
    cases Option.some.inj hpc

/-- A named call site is a call instruction with that name. -/
theorem rufName_ist {b : Befehl} {name : Identifier}
    (h : rufName b = some name) :
    ∃ args bind, b = .rufe name args bind := by
  cases b with
  | rufe v1 v2 v3 =>
      have hr : rufName (Befehl.rufe v1 v2 v3) = some v1 := rfl
      rw [hr] at h
      have e : v1 = name := Option.some.inj h
      subst e
      exact ⟨v2, v3, rfl⟩
  | literal v1 v2 =>
      rw [show rufName (Befehl.literal v1 v2) = none from rfl] at h; cases h
  | binaer v1 v2 =>
      rw [show rufName (Befehl.binaer v1 v2) = none from rfl] at h; cases h
  | binden v1 v2 =>
      rw [show rufName (Befehl.binden v1 v2) = none from rfl] at h; cases h
  | wahrheitswert v1 v2 =>
      rw [show rufName (Befehl.wahrheitswert v1 v2) = none from rfl] at h; cases h
  | lesen v1 v2 =>
      rw [show rufName (Befehl.lesen v1 v2) = none from rfl] at h; cases h
  | negativ v1 v2 =>
      rw [show rufName (Befehl.negativ v1 v2) = none from rfl] at h; cases h
  | negieren v1 =>
      rw [show rufName (Befehl.negieren v1) = none from rfl] at h; cases h
  | verneinen v1 =>
      rw [show rufName (Befehl.verneinen v1) = none from rfl] at h; cases h
  | teilen v1 =>
      rw [show rufName (Befehl.teilen v1) = none from rfl] at h; cases h
  | vergleichen v1 v2 =>
      rw [show rufName (Befehl.vergleichen v1 v2) = none from rfl] at h; cases h
  | springeWenn v1 v2 v3 =>
      rw [show rufName (Befehl.springeWenn v1 v2 v3) = none from rfl] at h; cases h
  | zuweisen v1 v2 v3 =>
      rw [show rufName (Befehl.zuweisen v1 v2 v3) = none from rfl] at h; cases h
  | zurueck v1 v2 =>
      rw [show rufName (Befehl.zurueck v1 v2) = none from rfl] at h; cases h
  | springe v1 =>
      rw [show rufName (Befehl.springe v1) = none from rfl] at h; cases h
  | blockEnde v1 =>
      rw [show rufName (Befehl.blockEnde v1) = none from rfl] at h; cases h
  | bindeWert v1 v2 v3 =>
      rw [show rufName (Befehl.bindeWert v1 v2 v3) = none from rfl] at h; cases h
  | definiere v1 v2 v3 v4 v5 v6 v7 v8 =>
      rw [show rufName (Befehl.definiere v1 v2 v3 v4 v5 v6 v7 v8) = none from rfl] at h; cases h
  | rueckVoid =>
      rw [show rufName (Befehl.rueckVoid) = none from rfl] at h; cases h
  | pruefeMass v1 =>
      rw [show rufName (Befehl.pruefeMass v1) = none from rfl] at h; cases h
  | setzePasszahl v1 v2 =>
      rw [show rufName (Befehl.setzePasszahl v1 v2) = none from rfl] at h; cases h
  | whileTest v1 v2 v3 =>
      rw [show rufName (Befehl.whileTest v1 v2 v3) = none from rfl] at h; cases h
  | forAnfang v1 v2 v3 v4 v5 v6 =>
      rw [show rufName (Befehl.forAnfang v1 v2 v3 v4 v5 v6) = none from rfl] at h; cases h
  | forTest v1 v2 =>
      rw [show rufName (Befehl.forTest v1 v2) = none from rfl] at h; cases h
  | forNaechster v1 v2 =>
      rw [show rufName (Befehl.forNaechster v1 v2) = none from rfl] at h; cases h
  | zurueckSprung v1 =>
      rw [show rufName (Befehl.zurueckSprung v1) = none from rfl] at h; cases h
  | starte v1 =>
      rw [show rufName (Befehl.starte v1) = none from rfl] at h; cases h
  | ende =>
      rw [show rufName (Befehl.ende) = none from rfl] at h; cases h
  | baueArray v1 v2 v3 =>
      rw [show rufName (Befehl.baueArray v1 v2 v3) = none from rfl] at h; cases h
  | liesArray v1 v2 v3 =>
      rw [show rufName (Befehl.liesArray v1 v2 v3) = none from rfl] at h; cases h
  | baueTupel v1 v2 =>
      rw [show rufName (Befehl.baueTupel v1 v2) = none from rfl] at h; cases h
  | liesTupelfeld v1 v2 v3 =>
      rw [show rufName (Befehl.liesTupelfeld v1 v2 v3) = none from rfl] at h; cases h
  | bindeTupel v1 v2 v3 =>
      rw [show rufName (Befehl.bindeTupel v1 v2 v3) = none from rfl] at h; cases h
  | definiereRecord v1 v2 v3 =>
      rw [show rufName (Befehl.definiereRecord v1 v2 v3) = none from rfl] at h; cases h
  | baueRecord v1 v2 v3 v4 v5 =>
      rw [show rufName (Befehl.baueRecord v1 v2 v3 v4 v5) = none from rfl] at h; cases h
  | liesRecordFeld v1 v2 v3 v4 v5 =>
      rw [show rufName (Befehl.liesRecordFeld v1 v2 v3 v4 v5) = none from rfl] at h; cases h
  | setzeRecordFeld v1 v2 v3 v4 v5 v6 =>
      rw [show rufName (Befehl.setzeRecordFeld v1 v2 v3 v4 v5 v6) = none from rfl] at h; cases h
  | definiereVariante v1 v2 v3 =>
      rw [show rufName (Befehl.definiereVariante v1 v2 v3) = none from rfl] at h; cases h
  | baueVariante v1 v2 v3 v4 v5 =>
      rw [show rufName (Befehl.baueVariante v1 v2 v3 v4 v5) = none from rfl] at h; cases h
  | waehleVariante v1 v2 v3 v4 v5 =>
      rw [show rufName (Befehl.waehleVariante v1 v2 v3 v4 v5) = none from rfl] at h; cases h
  | textLiteral v1 v2 =>
      rw [show rufName (Befehl.textLiteral v1 v2) = none from rfl] at h; cases h
  | textConcat v1 v2 v3 =>
      rw [show rufName (Befehl.textConcat v1 v2 v3) = none from rfl] at h; cases h
  | textIndex v1 v2 =>
      rw [show rufName (Befehl.textIndex v1 v2) = none from rfl] at h; cases h
  | substring v1 v2 =>
      rw [show rufName (Befehl.substring v1 v2) = none from rfl] at h; cases h
  | textLength v1 v2 =>
      rw [show rufName (Befehl.textLength v1 v2) = none from rfl] at h; cases h
  | definiereTraeger v1 v2 v3 v4 =>
      rw [show rufName (Befehl.definiereTraeger v1 v2 v3 v4) = none from rfl] at h; cases h
  | optionIstBesetzt v1 v2 =>
      rw [show rufName (Befehl.optionIstBesetzt v1 v2) = none from rfl] at h; cases h
  | definiereEffektgruppe v1 =>
      rw [show rufName (Befehl.definiereEffektgruppe v1) = none from rfl] at h; cases h
  | waehleUmgebung v1 v2 v3 =>
      rw [show rufName (Befehl.waehleUmgebung v1 v2 v3) = none from rfl] at h; cases h
  | bindeRegion v1 v2 =>
      rw [show rufName (Befehl.bindeRegion v1 v2) = none from rfl] at h; cases h
  | zugriff v1 =>
      rw [show rufName (Befehl.zugriff v1) = none from rfl] at h; cases h
  | faden v1 =>
      rw [show rufName (Befehl.faden v1) = none from rfl] at h; cases h
  | aussen v1 =>
      rw [show rufName (Befehl.aussen v1) = none from rfl] at h; cases h
  | maskiere v1 v2 =>
      rw [show rufName (Befehl.maskiere v1 v2) = none from rfl] at h; cases h
  | prioritaet v1 =>
      rw [show rufName (Befehl.prioritaet v1) = none from rfl] at h; cases h
  | sendeUnterbrechung v1 v2 =>
      rw [show rufName (Befehl.sendeUnterbrechung v1 v2) = none from rfl] at h; cases h
  | leiteLeitung v1 v2 v3 =>
      rw [show rufName (Befehl.leiteLeitung v1 v2 v3) = none from rfl] at h; cases h
  | emit v1 v2 =>
      rw [show rufName (Befehl.emit v1 v2) = none from rfl] at h; cases h
  | release v1 v2 v3 v4 v5 =>
      rw [show rufName (Befehl.release v1 v2 v3 v4 v5) = none from rfl] at h; cases h

/-- A returning instruction is a value return or a void return. -/
theorem istRueckkehr_ist {b : Befehl}
    (h : istRueckkehr b = true) :
    (∃ src target, b = .zurueck src target) ∨ b = .rueckVoid := by
  cases b with
  | rueckVoid =>
      exact Or.inr rfl
  | zurueck v1 v2 =>
      exact Or.inl ⟨v1, v2, rfl⟩
  | literal v1 v2 =>
      rw [show istRueckkehr (Befehl.literal v1 v2) = false from rfl] at h; cases h
  | binaer v1 v2 =>
      rw [show istRueckkehr (Befehl.binaer v1 v2) = false from rfl] at h; cases h
  | binden v1 v2 =>
      rw [show istRueckkehr (Befehl.binden v1 v2) = false from rfl] at h; cases h
  | wahrheitswert v1 v2 =>
      rw [show istRueckkehr (Befehl.wahrheitswert v1 v2) = false from rfl] at h; cases h
  | lesen v1 v2 =>
      rw [show istRueckkehr (Befehl.lesen v1 v2) = false from rfl] at h; cases h
  | negativ v1 v2 =>
      rw [show istRueckkehr (Befehl.negativ v1 v2) = false from rfl] at h; cases h
  | negieren v1 =>
      rw [show istRueckkehr (Befehl.negieren v1) = false from rfl] at h; cases h
  | verneinen v1 =>
      rw [show istRueckkehr (Befehl.verneinen v1) = false from rfl] at h; cases h
  | teilen v1 =>
      rw [show istRueckkehr (Befehl.teilen v1) = false from rfl] at h; cases h
  | vergleichen v1 v2 =>
      rw [show istRueckkehr (Befehl.vergleichen v1 v2) = false from rfl] at h; cases h
  | springeWenn v1 v2 v3 =>
      rw [show istRueckkehr (Befehl.springeWenn v1 v2 v3) = false from rfl] at h; cases h
  | zuweisen v1 v2 v3 =>
      rw [show istRueckkehr (Befehl.zuweisen v1 v2 v3) = false from rfl] at h; cases h
  | springe v1 =>
      rw [show istRueckkehr (Befehl.springe v1) = false from rfl] at h; cases h
  | blockEnde v1 =>
      rw [show istRueckkehr (Befehl.blockEnde v1) = false from rfl] at h; cases h
  | bindeWert v1 v2 v3 =>
      rw [show istRueckkehr (Befehl.bindeWert v1 v2 v3) = false from rfl] at h; cases h
  | definiere v1 v2 v3 v4 v5 v6 v7 v8 =>
      rw [show istRueckkehr (Befehl.definiere v1 v2 v3 v4 v5 v6 v7 v8) = false from rfl] at h; cases h
  | rufe v1 v2 v3 =>
      rw [show istRueckkehr (Befehl.rufe v1 v2 v3) = false from rfl] at h; cases h
  | pruefeMass v1 =>
      rw [show istRueckkehr (Befehl.pruefeMass v1) = false from rfl] at h; cases h
  | setzePasszahl v1 v2 =>
      rw [show istRueckkehr (Befehl.setzePasszahl v1 v2) = false from rfl] at h; cases h
  | whileTest v1 v2 v3 =>
      rw [show istRueckkehr (Befehl.whileTest v1 v2 v3) = false from rfl] at h; cases h
  | forAnfang v1 v2 v3 v4 v5 v6 =>
      rw [show istRueckkehr (Befehl.forAnfang v1 v2 v3 v4 v5 v6) = false from rfl] at h; cases h
  | forTest v1 v2 =>
      rw [show istRueckkehr (Befehl.forTest v1 v2) = false from rfl] at h; cases h
  | forNaechster v1 v2 =>
      rw [show istRueckkehr (Befehl.forNaechster v1 v2) = false from rfl] at h; cases h
  | zurueckSprung v1 =>
      rw [show istRueckkehr (Befehl.zurueckSprung v1) = false from rfl] at h; cases h
  | starte v1 =>
      rw [show istRueckkehr (Befehl.starte v1) = false from rfl] at h; cases h
  | ende =>
      rw [show istRueckkehr (Befehl.ende) = false from rfl] at h; cases h
  | baueArray v1 v2 v3 =>
      rw [show istRueckkehr (Befehl.baueArray v1 v2 v3) = false from rfl] at h; cases h
  | liesArray v1 v2 v3 =>
      rw [show istRueckkehr (Befehl.liesArray v1 v2 v3) = false from rfl] at h; cases h
  | baueTupel v1 v2 =>
      rw [show istRueckkehr (Befehl.baueTupel v1 v2) = false from rfl] at h; cases h
  | liesTupelfeld v1 v2 v3 =>
      rw [show istRueckkehr (Befehl.liesTupelfeld v1 v2 v3) = false from rfl] at h; cases h
  | bindeTupel v1 v2 v3 =>
      rw [show istRueckkehr (Befehl.bindeTupel v1 v2 v3) = false from rfl] at h; cases h
  | definiereRecord v1 v2 v3 =>
      rw [show istRueckkehr (Befehl.definiereRecord v1 v2 v3) = false from rfl] at h; cases h
  | baueRecord v1 v2 v3 v4 v5 =>
      rw [show istRueckkehr (Befehl.baueRecord v1 v2 v3 v4 v5) = false from rfl] at h; cases h
  | liesRecordFeld v1 v2 v3 v4 v5 =>
      rw [show istRueckkehr (Befehl.liesRecordFeld v1 v2 v3 v4 v5) = false from rfl] at h; cases h
  | setzeRecordFeld v1 v2 v3 v4 v5 v6 =>
      rw [show istRueckkehr (Befehl.setzeRecordFeld v1 v2 v3 v4 v5 v6) = false from rfl] at h; cases h
  | definiereVariante v1 v2 v3 =>
      rw [show istRueckkehr (Befehl.definiereVariante v1 v2 v3) = false from rfl] at h; cases h
  | baueVariante v1 v2 v3 v4 v5 =>
      rw [show istRueckkehr (Befehl.baueVariante v1 v2 v3 v4 v5) = false from rfl] at h; cases h
  | waehleVariante v1 v2 v3 v4 v5 =>
      rw [show istRueckkehr (Befehl.waehleVariante v1 v2 v3 v4 v5) = false from rfl] at h; cases h
  | textLiteral v1 v2 =>
      rw [show istRueckkehr (Befehl.textLiteral v1 v2) = false from rfl] at h; cases h
  | textConcat v1 v2 v3 =>
      rw [show istRueckkehr (Befehl.textConcat v1 v2 v3) = false from rfl] at h; cases h
  | textIndex v1 v2 =>
      rw [show istRueckkehr (Befehl.textIndex v1 v2) = false from rfl] at h; cases h
  | substring v1 v2 =>
      rw [show istRueckkehr (Befehl.substring v1 v2) = false from rfl] at h; cases h
  | textLength v1 v2 =>
      rw [show istRueckkehr (Befehl.textLength v1 v2) = false from rfl] at h; cases h
  | definiereTraeger v1 v2 v3 v4 =>
      rw [show istRueckkehr (Befehl.definiereTraeger v1 v2 v3 v4) = false from rfl] at h; cases h
  | optionIstBesetzt v1 v2 =>
      rw [show istRueckkehr (Befehl.optionIstBesetzt v1 v2) = false from rfl] at h; cases h
  | definiereEffektgruppe v1 =>
      rw [show istRueckkehr (Befehl.definiereEffektgruppe v1) = false from rfl] at h; cases h
  | waehleUmgebung v1 v2 v3 =>
      rw [show istRueckkehr (Befehl.waehleUmgebung v1 v2 v3) = false from rfl] at h; cases h
  | bindeRegion v1 v2 =>
      rw [show istRueckkehr (Befehl.bindeRegion v1 v2) = false from rfl] at h; cases h
  | zugriff v1 =>
      rw [show istRueckkehr (Befehl.zugriff v1) = false from rfl] at h; cases h
  | faden v1 =>
      rw [show istRueckkehr (Befehl.faden v1) = false from rfl] at h; cases h
  | aussen v1 =>
      rw [show istRueckkehr (Befehl.aussen v1) = false from rfl] at h; cases h
  | maskiere v1 v2 =>
      rw [show istRueckkehr (Befehl.maskiere v1 v2) = false from rfl] at h; cases h
  | prioritaet v1 =>
      rw [show istRueckkehr (Befehl.prioritaet v1) = false from rfl] at h; cases h
  | sendeUnterbrechung v1 v2 =>
      rw [show istRueckkehr (Befehl.sendeUnterbrechung v1 v2) = false from rfl] at h; cases h
  | leiteLeitung v1 v2 v3 =>
      rw [show istRueckkehr (Befehl.leiteLeitung v1 v2 v3) = false from rfl] at h; cases h
  | emit v1 v2 =>
      rw [show istRueckkehr (Befehl.emit v1 v2) = false from rfl] at h; cases h
  | release v1 v2 v3 v4 v5 =>
      rw [show istRueckkehr (Befehl.release v1 v2 v3 v4 v5) = false from rfl] at h; cases h

end Gabbro.Core.Annahme.Klausel.Wirkung
