module

public import Core.Annahme.Klausel.Wirkung.FormenBeweise
public import Core.Annahme.Klausel.Wirkung.Geradlinig

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Wirkung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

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
