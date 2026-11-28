module

public import Core.Beobachtung.Fluss.Beschriftung.Offen.Quellanschluss

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Ast.Semantik Katalog Maschine

/-- A source output site is reached from a successful ideal start and appends
    its ordinary public journal event. -/
def QuellAusgabeLaufAussage : Prop :=
  ∃ (platform : Plattform) (text : Text.RawText) (E : Ast.Semantik.Einheit),
    Bezeichnet platform .unit text E ∧ Annahme.Quelle.Akzeptiert E ∧
    ∃ start initial f c v w plan n kanal wert, (I.start E start).2 = .ok initial ∧
      E.system.IErreichbar initial v ∧ FormSchritt E f c v w plan n ∧
      oeffentlich (E.etiketten.ausgabe kanal) = true ∧
      Ausgabe.wert kanal wert ∈ AusgabeZuwachs E c v n

theorem quellAusgabe_zusammensetzen
    (lauf : QuellAusgabeLaufAussage) : QuellAusgabeAussage :=
  ⟨fun _ _ _ _ accepted _ _ _ _ _ _ step => quellAusgabe_anhaengen accepted step, lauf⟩

/-- The release table is indexed by elaborated instruction positions. Every
    populated entry comes from the corresponding source declaration. -/
def QuellFreigabeTabelleAussage (deklariert : Ast.Unit → Nat → Option ReleaseDekl) : Prop :=
  ∀ platform (tree : Ast.Unit) (E : Ast.Semantik.Einheit),
    ZugelassenElaboriert (category := .unit) platform tree E →
      ∀ stelle, match deklariert tree stelle with
      | none => E.fluss.freigabe stelle = none
      | some r => r.stelle = stelle ∧ r.ziel = ∅ ∧ r.pruefe = true ∧
          ∃ g, E.fluss.freigabe stelle = some g ∧ r.gilt g ∧
            E.etiketten.ausgabe g.kanal = r.ziel

/-- A release event contains the site and source label of its declaration
    and a value on which the written projection is defined. -/
def QuellFreigabeSchrittAussage (deklariert : Ast.Unit → Nat → Option ReleaseDekl) : Prop :=
  ∀ platform (tree : Ast.Unit) (E : Ast.Semantik.Einheit),
    ZugelassenElaboriert (category := .unit) platform tree E →
      ∀ f c v w plan n stelle quelle wert,
        Annahme.Quelle.Akzeptiert E → FormSchritt E f c v w plan n →
        Ausgabe.freigabe stelle quelle wert ∈ AusgabeZuwachs E c v n →
        ∃ r projiziert, deklariert tree stelle = some r ∧ quelle = r.quelle ∧
          r.projektion.auswerten wert = some projiziert

/-- A release statement is reachable and appends an entry to the ideal journal. -/
def QuellFreigabeLaufAussage : Prop :=
  ∃ (platform : Plattform) (tree : Ast.Unit) (E : Ast.Semantik.Einheit),
    ZugelassenElaboriert (category := .unit) platform tree E ∧ Annahme.Quelle.Akzeptiert E ∧
    ∃ start initial f c v w plan n stelle quelle wert, (I.start E start).2 = .ok initial ∧
      E.system.IErreichbar initial v ∧ FormSchritt E f c v w plan n ∧
      Ausgabe.freigabe stelle quelle wert ∈ AusgabeZuwachs E c v n

theorem quellFreigabe_zusammensetzen {deklariert}
    (tabelle : QuellFreigabeTabelleAussage deklariert)
    (schritt : QuellFreigabeSchrittAussage deklariert)
    (lauf : QuellFreigabeLaufAussage) : QuellFreigabeAussage deklariert :=
  ⟨fun platform tree E meaning =>
      ⟨tabelle platform tree E meaning, schritt platform tree E meaning⟩,
    lauf⟩

end Gabbro.Core.Beobachtung
