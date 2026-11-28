module

public import Core.Annahme.Quellbindung
public import Core.Beobachtung.Nichtinterferenz
public import Core.Beobachtung.Fluss.Beschriftung.Beweise.FreigabeProjektion

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Ast.Semantik Katalog Maschine

theorem quellAusgabe_anhaengen {E : Ast.Semantik.Einheit} {plan : Ast.Semantik.Plan}
    (accepted : Annahme.Quelle.Akzeptiert E) (step : FormSchritt E f c v w plan n) :
    E.fluss.ausgaben (n.lokal c) = E.fluss.ausgaben (v.lokal c) ++ AusgabeZuwachs E c v n :=
  (((Annahme.akzeptiert_fluss accepted.regeln).2 f).1 c v w plan n step).1.1

/-- The ideal output journal of a denoted source unit grows by appending.
    A public ordinary output actually occurs in an accepted source unit. -/
def QuellAusgabeAussage : Prop :=
  (∀ platform text (E : Ast.Semantik.Einheit), Bezeichnet platform .unit text E →
    Annahme.Quelle.Akzeptiert E →
    ∀ f c v w plan n, FormSchritt E f c v w plan n →
      E.fluss.ausgaben (n.lokal c) = E.fluss.ausgaben (v.lokal c) ++ AusgabeZuwachs E c v n) ∧
  (∃ (platform : Plattform) (text : Text.RawText) (E : Ast.Semantik.Einheit),
    Bezeichnet platform .unit text E ∧
    Annahme.Quelle.Akzeptiert E ∧
    ∃ start initial f c v w plan n kanal wert, (I.start E start).2 = .ok initial ∧
      E.system.IErreichbar initial v ∧ FormSchritt E f c v w plan n ∧
      oeffentlich (E.etiketten.ausgabe kanal) = true ∧
      Ausgabe.wert kanal wert ∈ AusgabeZuwachs E c v n)

/-- A declaration reader for the release statements of a typed source unit must
    enumerate their actual instruction positions and their proven projections. -/
def QuellFreigabeAussage (deklariert : Ast.Unit → Nat → Option ReleaseDekl) : Prop :=
  (∀ platform (tree : Ast.Unit) (E : Ast.Semantik.Einheit),
    ZugelassenElaboriert (category := .unit) platform tree E →
      (∀ stelle, match deklariert tree stelle with
        | none => E.fluss.freigabe stelle = none
        | some r => r.stelle = stelle ∧ r.ziel = ∅ ∧ r.pruefe = true ∧
            ∃ g, E.fluss.freigabe stelle = some g ∧ r.gilt g ∧
              E.etiketten.ausgabe g.kanal = r.ziel) ∧
      (∀ f c v w plan n stelle quelle wert,
        Annahme.Quelle.Akzeptiert E → FormSchritt E f c v w plan n →
        Ausgabe.freigabe stelle quelle wert ∈ AusgabeZuwachs E c v n →
        ∃ r projiziert, deklariert tree stelle = some r ∧ quelle = r.quelle ∧
          r.projektion.auswerten wert = some projiziert)) ∧
  (∃ (platform : Plattform) (tree : Ast.Unit) (E : Ast.Semantik.Einheit),
    ZugelassenElaboriert (category := .unit) platform tree E ∧ Annahme.Quelle.Akzeptiert E ∧
    ∃ start initial f c v w plan n stelle quelle wert, (I.start E start).2 = .ok initial ∧
      E.system.IErreichbar initial v ∧ FormSchritt E f c v w plan n ∧
      Ausgabe.freigabe stelle quelle wert ∈ AusgabeZuwachs E c v n)

/-- A continuation saves its caller's frame just before advancing the program
    counter, including when a result is to be bound at the resumed position. -/
def quellFortsetzungSicht (β : Beschriftung) (k : Fortsetzung) : Fortsetzung :=
  let aufruf := k.pc - 1
  { k with
    temp := fun slot => if oeffentlich (β.temp aufruf slot) then k.temp slot else none
    lokale := maskiereLokal (β.lokal aufruf) 0 k.lokale }

/-- The local observation masks the contents saved by calls using the caller's row. -/
def QuellAufrufEtikettAussage : Prop :=
  ∀ (p : Fragment) platform c (frame : Ast.Semantik.Rahmen),
    (((p.einheit platform).fluss.lokal c).lesen frame ⟨0, Nat.zero_lt_one⟩).fortsetzungen =
      frame.fortsetzungen.map (quellFortsetzungSicht p.quellBeschriftung)

/-- The source endpoint policy supplies the endpoint component of the unit's
    observation labels. A denoted unit classifies a selected endpoint as high. -/
def QuellEndpunktAussage (pegel : Ast.Unit → Endpunkt → Etikett) : Prop :=
  (∀ platform (tree : Ast.Unit) (E : Ast.Semantik.Einheit),
    ZugelassenElaboriert (category := .unit) platform tree E →
      ∀ e, E.etiketten.endpunkt e = pegel tree e) ∧
  (∃ (platform : Plattform) (tree : Ast.Unit) (E : Ast.Semantik.Einheit)
      (name : Ast.Identifier) (abi : DienstAbi) (row : FirmwareZeile),
    ZugelassenElaboriert (category := .unit) platform tree E ∧
      (name, abi, row) ∈ (fragment .unit tree).environment ∧
      oeffentlich (pegel tree row.endpunkt) = false)

/-- Read endpoint labels from the declarations, including aliases of a selected endpoint. -/
def quellEndpunktPegel (tree : Ast.Unit) (e : Endpunkt) : Etikett :=
  (fragment .unit tree).endpunktEtikett e

def QuellEndpunktTabelleAussage : Prop :=
  ∀ platform (tree : Ast.Unit) (E : Ast.Semantik.Einheit),
    ZugelassenElaboriert (category := .unit) platform tree E →
      ∀ e, E.etiketten.endpunkt e = quellEndpunktPegel tree e

theorem quellEndpunktTabelle : QuellEndpunktTabelleAussage := by
  intro platform tree E elaborated e
  rw [elab_vollstaendig elaborated.1] <;> rfl

def QuellEndpunktAuswahlAussage : Prop :=
  ∃ (platform : Plattform) (tree : Ast.Unit) (E : Ast.Semantik.Einheit)
      (name : Ast.Identifier) (abi : DienstAbi) (row : FirmwareZeile),
    ZugelassenElaboriert (category := .unit) platform tree E ∧
      (name, abi, row) ∈ (fragment .unit tree).environment ∧
      oeffentlich (quellEndpunktPegel tree row.endpunkt) = false

theorem quellEndpunktAuswahl_erfuellbar : QuellEndpunktAuswahlAussage := by
  let tree : Ast.Unit := ⟨[], .step (.environment mainName .biosInterrupt .biosServices true) .done⟩
  let E := elaborieren .x86_64 (category := .unit) tree
  refine ⟨.x86_64, tree, E, mainName, .biosInterrupt, .biosServices, ⟨rfl, ?_, rfl⟩,
    List.mem_cons_self, pegel_secret_verborgen⟩
  change ([mainName.val] : List Text.RawText).Nodup ∧
    ∀ e ∈ [(mainName, DienstAbi.biosInterrupt, FirmwareZeile.biosServices)],
      e.2.2.zugelassen Plattform.x86_64.katalog e.2.1
  refine ⟨List.nodup_singleton _, ?_⟩
  intro e present
  obtain rfl := List.mem_singleton.mp present
  refine ⟨?_, rfl⟩
  simp only [Katalog.enthaelt, Plattform.katalog, Plattform.zeilen, Plattform.endpunkte,
    FirmwareZeile.endpunkt, List.map_cons, List.mem_append, List.mem_cons, eq_self, or_true, true_or]

theorem quellEndpunktAussage_beweis : QuellEndpunktAussage quellEndpunktPegel :=
  ⟨quellEndpunktTabelle, quellEndpunktAuswahl_erfuellbar⟩

theorem quellEndpunkt_frage {p : Fragment} {platform : Plattform} {q : Frage}
    (secret : oeffentlich ((p.einheit platform).etiketten.endpunkt q.endpoint) = false) :
    oeffentlich ((p.einheit platform).etiketten.frage q) = false := by
  have compartment := Finset.nonempty_iff_ne_empty.mpr (decide_eq_false_iff_not.mp secret)
  obtain ⟨level, member⟩ := compartment
  exact ((p.einheit platform).etiketten.frage_hoch_iff q).mpr ⟨level, Or.inl member⟩

/-- The source loader's two refusal tests depend on public image data and on
    the public size of the granted regions, including with a memory ceiling. -/
def QuellLadeerfolgAussage : Prop :=
  ∀ (p : Fragment) platform (grenzen : Schrankendaten Nat Ast.Semantik.Rahmen)
    (H₁ H₂ : Katalog.Umgebung) (s₁ s₂ : AussenStart),
    let E := p.einheit platform grenzen
    GleicheNiedrigeUmgebung E H₁ H₂ → NiedrigGleich E s₁ s₂ →
    (E.laden s₁ (H₁.lade E.bild)).isSome = (E.laden s₂ (H₂.lade E.bild)).isSome

theorem quellLadeerfolgAussage_beweis : QuellLadeerfolgAussage := by
  intro p platform grenzen H₁ H₂ s₁ s₂ E gleichUmgebung gleichStart
  have bilder :
      (fun b : Bild => b.beobachtung (H₁.lade b)) = (fun b : Bild => b.beobachtung (H₂.lade b)) :=
    congrArg (fun p => p.2.2.2.2.1) gleichUmgebung
  have beobachtung := congrFun bilder bild
  have eintraege : (H₁.lade bild).starts = (H₂.lade bild).starts :=
    congrArg Ladebild.starts beobachtung
  have bytes : (H₁.lade bild).bytes = (H₂.lade bild).bytes :=
    congrArg Ladebild.startBytes beobachtung
  have voll : startRegionVoll grenzen.speicher s₁ = startRegionVoll grenzen.speicher s₂ :=
    startRegionVoll_niedrig E gleichStart
  change (laden p.eingang p.eintritte p.speicher platform s₁ (H₁.lade bild) grenzen.speicher).isSome =
    (laden p.eingang p.eintritte p.speicher platform s₂ (H₂.lade bild) grenzen.speicher).isSome
  unfold laden ladeStartbuchung
  rw [eintraege, bytes, voll]
  split
  · split <;> rfl
  · rfl

/-- Source acceptance supplies canonical flow, public loader success and a
    comparison run for each admitted start under the same public policy. -/
def QuellVergleichsgrundlageAussage : Prop :=
  ∀ platform text (E : Ast.Semantik.Einheit), Bezeichnet platform .unit text E →
    Annahme.Quelle.Akzeptiert E →
    (∃ tree, Ast.Parse (category := .unit) text tree ∧ E = (fragment .unit tree).einheit platform ∧
      FlussLokal E) ∧
    (∀ (H₁ H₂ : Katalog.Umgebung) (s₁ s₂ : AussenStart),
      GleicheNiedrigeUmgebung E H₁ H₂ → NiedrigGleich E s₁ s₂ →
      (E.laden s₁ (H₁.lade E.bild)).isSome = (E.laden s₂ (H₂.lade E.bild)).isSome) ∧
    ∀ (H₁ H₂ : Katalog.Umgebung) (ρ₁ : Lauf E) s₂,
      Laeufe E H₁ ρ₁ → Hardware E.katalog H₂ → GleicheNiedrigeUmgebung E H₁ H₂ →
      E.ZulStart H₂ s₂ → NiedrigGleich E ρ₁.start s₂ →
      ∃ (ρ₂ : Lauf E), ρ₂.start = s₂ ∧ Vergleich E H₁ H₂ ρ₁ ρ₂
theorem quellVergleichsgrundlageAussage_beweis : QuellVergleichsgrundlageAussage := by
  intro platform text E source accepted
  obtain ⟨tree, parsed, same, _⟩ := source
  have meaning := elab_vollstaendig same
  subst E
  refine ⟨⟨tree, parsed, rfl, Annahme.akzeptiert_fluss accepted.regeln⟩, ?_, ?_⟩
  · exact quellLadeerfolgAussage_beweis (fragment .unit tree) platform .leer
  · intro H₁ H₂ ρ₁ s₂ lauf hardware umgebung zul start
    obtain ⟨ρ₂, admitted, same, politik⟩ := vergleichslauf _ lauf hardware umgebung zul start
    refine ⟨ρ₂, same, lauf, admitted, umgebung, ?_, politik⟩
    rw [same]
    exact start
/-- Every compared pair of runs of an accepted source has equivalent
    observations. A pair records different replies to one high question. -/
def QuellVergleichslaufAussage : Prop :=
  QuellVergleichsgrundlageAussage ∧
  (∀ platform text (E : Ast.Semantik.Einheit), Bezeichnet platform .unit text E →
    Annahme.Quelle.Akzeptiert E →
    ∀ H₁ H₂ (ρ₁ ρ₂ : Lauf E), Vergleich E H₁ H₂ ρ₁ ρ₂ →
      NiedrigAequiv E (NiedrigeBeob E ρ₁) (NiedrigeBeob E ρ₂)) ∧
  (∃ (platform : Plattform) (text : Text.RawText) (E : Ast.Semantik.Einheit),
    Bezeichnet platform .unit text E ∧
    Annahme.Quelle.Akzeptiert E ∧
    ∃ (H₁ H₂ : Katalog.Umgebung) (ρ₁ ρ₂ : Lauf E), Vergleich E H₁ H₂ ρ₁ ρ₂ ∧
      ∃ t₁ t₂ a₁ a₂ spur₁ spur₂,
        ρ₁.zeit.spur t₁ = some (.antwort a₁, spur₁) ∧
        ρ₂.zeit.spur t₂ = some (.antwort a₂, spur₂) ∧
        a₁.question = a₂.question ∧ a₁.questionInstance = a₂.questionInstance ∧
        oeffentlich (E.etiketten.frage a₁.question) = false ∧ a₁.reply ≠ a₂.reply)

end Gabbro.Core.Beobachtung
