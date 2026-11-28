module

public import Core.Beobachtung.Fluss.Beschriftung.Offen.Quellanschluss
public import Core.Beobachtung.Fluss.Beweise.Gesamt
public import Core.Beobachtung.Fluss.Beweise.Zugriff.NI
public import Core.Ziel.Korrektheit.Beweise.Zusammensetzung.VergleichSpuren

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Ast.Semantik Katalog Maschine

def QuellVergleichFadenAussage : Prop :=
  ∀ (p : Fragment) platform z,
    Annahme.Quelle.Akzeptiert (p.einheit platform) →
    RegelFluss (p.einheit platform) (.faden z) → RegelNIPflicht (p.einheit platform) (.faden z)

def QuellVergleichAussenAussage : Prop :=
  ∀ (p : Fragment) platform z,
    Annahme.Quelle.Akzeptiert (p.einheit platform) →
    RegelFluss (p.einheit platform) (.aussen z) → RegelNIPflicht (p.einheit platform) (.aussen z)

/-- Both reply deliveries preserve coupling, including when a high request
    receives independently chosen catalogue-admitted replies. -/
def QuellVergleichAntwortAussage : Prop :=
  ProtokollwahlNI fun
    | .antwort _ => True
    | .kontext .. | .interrupt _ | .absturz => False

/-- An idle cut of an accepted fragment with memory and protocol steps keeps coupling. -/
def QuellVergleichPauseAussage : Prop :=
  ∀ (p : Fragment) platform, Annahme.Quelle.Akzeptiert (p.einheit platform) →
    PausenNIPflicht (p.einheit platform)

def QuellVergleichSpurAussage : Prop :=
  ∀ platform text (E : Ast.Semantik.Einheit), Bezeichnet platform .unit text E →
    Annahme.Quelle.Akzeptiert E →
    ∀ H₁ H₂ (ρ₁ ρ₂ : Lauf E), Vergleich E H₁ H₂ ρ₁ ρ₂ →
      NiedrigAequiv E (NiedrigeBeob E ρ₁) (NiedrigeBeob E ρ₂)

theorem quellVergleichSpur_beweis : QuellVergleichSpurAussage :=
  fun _ _ E _ accepted _ _ _ _ vergleich => Ziel.Korrektheit.vergleichSpuren E accepted vergleich

def QuellVergleichAntwortLaufAussage : Prop :=
  ∃ (platform : Plattform) (text : Text.RawText) (E : Ast.Semantik.Einheit),
    Bezeichnet platform .unit text E ∧ Annahme.Quelle.Akzeptiert E ∧
    ∃ (H₁ H₂ : Umgebung) (ρ₁ ρ₂ : Lauf E), Vergleich E H₁ H₂ ρ₁ ρ₂ ∧
      ∃ t₁ t₂ a₁ a₂ spur₁ spur₂,
        ρ₁.zeit.spur t₁ = some (.antwort a₁, spur₁) ∧
        ρ₂.zeit.spur t₂ = some (.antwort a₂, spur₂) ∧
        a₁.question = a₂.question ∧ a₁.questionInstance = a₂.questionInstance ∧
        oeffentlich (E.etiketten.frage a₁.question) = false ∧ a₁.reply ≠ a₂.reply

private theorem quellVergleich_privat (p : Fragment) (platform : Plattform) (f : Befehl)
    (privat : f.Privat) (flow : RegelFluss (p.einheit platform) f) :
    RegelNIPflicht (p.einheit platform) f := by
  cases familie : f.familie with
  | skalar => exact skalarNI p platform f familie flow
  | kontrollfluss => exact kontrollflussNI p platform f familie flow
  | aufrufSchleife => exact aufrufSchleifeNI p platform f familie flow
  | aggregat => exact aggregatNI p platform f familie flow
  | text => exact textNI p platform f familie flow
  | variante => exact varianteNI p platform f familie flow
  | zugriff => exact (Befehl.privat_ne_zugriff privat familie).elim

theorem quellVergleichSpur_zusammensetzen
    (faden : QuellVergleichFadenAussage) (aussen : QuellVergleichAussenAussage)
    (antwort : QuellVergleichAntwortAussage) (pause : QuellVergleichPauseAussage) :
    QuellVergleichSpurAussage := by
  intro platform text E denoted accepted H₁ H₂ ρ₁ ρ₂ vergleich
  obtain ⟨tree, _, elaborated, _⟩ := denoted
  obtain rfl := elab_vollstaendig elaborated
  let p := fragment .unit tree
  have flow := Annahme.akzeptiert_fluss accepted.regeln
  apply ni_spur_aus_pflichten _ vergleich
  refine ⟨fragment_start_ni p platform flow.1, ?_, ?_, pause p platform accepted⟩
  · intro f
    by_cases access : ∃ z, f = .zugriff z
    · obtain ⟨z, rfl⟩ := access
      exact zugriffFormNI p platform z (flow.2 _)
    by_cases thread : ∃ z, f = .faden z
    · obtain ⟨z, rfl⟩ := thread
      exact faden p platform z accepted (flow.2 _)
    by_cases outside : ∃ z, f = .aussen z
    · obtain ⟨z, rfl⟩ := outside
      exact aussen p platform z accepted (flow.2 _)
    exact quellVergleich_privat p platform f
      (Befehl.privat_von_kein_zugriff (fun z h => access ⟨z, h⟩) (fun z h => thread ⟨z, h⟩)
        (fun z h => outside ⟨z, h⟩)) (flow.2 f)
  · intro h₁ h₂ left right compared predictor t w spur step protocol coupled
    cases w with
    | kontext c choice => exact False.elim protocol
    | antwort a => exact antwort p platform compared predictor t (.antwort a) spur step trivial coupled
    | interrupt a => exact interruptNI p platform compared predictor t (.interrupt a) spur step trivial coupled
    | absturz => exact absturzNI p platform compared predictor t .absturz spur step trivial coupled

theorem quellVergleichslauf_zusammensetzen
    (spur : QuellVergleichSpurAussage) (lauf : QuellVergleichAntwortLaufAussage) :
    QuellVergleichslaufAussage :=
  ⟨quellVergleichsgrundlageAussage_beweis, spur, lauf⟩

end Gabbro.Core.Beobachtung
