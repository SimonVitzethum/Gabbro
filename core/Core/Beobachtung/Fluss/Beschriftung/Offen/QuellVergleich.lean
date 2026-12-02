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
    | .kontext .. | .interrupt _ | .absturz | .iommu .. => False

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

/-- An absence-of-answers theorem for every canonical fragment excludes the
    source comparison that requires two different answers to one question. -/
theorem quellVergleichAntwortLauf_widerspruch (keineAntwort : AntwortNIAussage) :
    ¬ QuellVergleichAntwortLaufAussage := by
  rintro ⟨platform, text, E, denoted, _, H₁, H₂, ρ₁, ρ₂, vergleich,
    t₁, t₂, a₁, a₂, spur₁, spur₂, links, rechts, rest⟩
  obtain ⟨tree, _, elaborated, _⟩ := denoted
  obtain rfl := elab_vollstaendig elaborated
  exact keineAntwort (fragment .unit tree) platform H₁ ρ₁ vergleich.links t₁ a₁ spur₁ links

/-- The pinned source-comparison run statement is false while canonical fragments
    ask no outside question: its third conjunct needs two different answers to one
    question in admitted runs, which `antwortNI` excludes via
    `quellVergleichAntwortLauf_widerspruch`. -/
theorem quellVergleichslauf_falsch : ¬ QuellVergleichslaufAussage := by
  intro h
  exact quellVergleichAntwortLauf_widerspruch antwortNI h.2.2

/-- Changing the synchronization cuts cannot match a public event whose prefix
    is longer than every prefix of the other run. -/
theorem quellVergleichSpur_fehlendesEreignis {E : Ast.Semantik.Einheit}
    {ρ₁ ρ₂ : Lauf E} (predictor : Praediktor) (t : Nat)
    (kuerzer : ∀ u, (NiedrigeBeob E ρ₂ predictor u).length <
      (NiedrigeBeob E ρ₁ predictor t).length) :
    ¬ NiedrigAequiv E (NiedrigeBeob E ρ₁) (NiedrigeBeob E ρ₂) := by
  intro gleich
  obtain ⟨u, deckung⟩ := (gleich predictor).1 t
  have laenge := List.Forall₂.length_eq deckung
  rw [List.length_take] at laenge
  have strict := kuerzer u
  omega

/-- The public schedule observes the core slot at every cut. When the slot
    is empty, the core projection does not distinguish a secret delivery from idling. -/
theorem quellVergleich_kernAuswahl {E : Ast.Semantik.Einheit}
    {H₁ H₂ : Umgebung} {ρ₁ ρ₂ : Lauf E} (vergleich : Vergleich E H₁ H₂ ρ₁ ρ₂)
    (t : Nat) : (ρ₁.hw.angebot t).core = (ρ₂.hw.angebot t).core :=
  congrArg (fun p => (p.1 t).1) vergleich.politik

/-- A high arrival leaves the public view of the next answer unchanged,
    including when the receiving context had no previous unconsumed answer. -/
theorem quellAntwortSicht_geheimeAnkunft (E : Ast.Semantik.Einheit) (s : Ast.Semantik.Zustand)
    (c : Kontext) (a : AntwortEreignis)
    (secret : oeffentlich (E.etiketten.frage a.question) = false) :
    AntwortSicht E (s.antwort a) c = AntwortSicht E s c := by
  let xs := s.angekommen c
  let neu := [a].filter (fun e => e.context == c.nummer)
  let i := s.verworfen c + s.verbraucht c
  let sicht := fun (e : AntwortEreignis) => sichtbar (E.etiketten.frage e.question) e
  have append : (s.antwort a).angekommen c = xs ++ neu := by
    simp only [Zustand.antwort, Zustand.angekommen, List.filter_append, xs, neu]
  unfold AntwortSicht Zustand.naechsteAntwort
  rw [append]
  change ((xs ++ neu)[i]?).bind sicht = (xs[i]?).bind sicht
  by_cases inside : i < xs.length
  · rw [List.getElem?_append_left inside]
  · have after := Nat.le_of_not_gt inside
    rw [List.getElem?_append_right after, List.getElem?_eq_none after]
    cases selected : neu[i - xs.length]? with
    | none => rfl
    | some e =>
      have member : e ∈ [a] := List.mem_of_mem_filter (List.mem_of_getElem? selected)
      obtain rfl := List.mem_singleton.mp member
      simp only [Option.bind_some, Option.bind_none, sicht, sichtbar, secret, Bool.false_eq_true, if_false]

/-- Secret arrivals preserve the public source state even when their graph
    event extends the implementation history. -/
theorem quellAntwort_geheim_stottert (E : Ast.Semantik.Einheit) (s : Ast.Semantik.Zustand)
    (a : AntwortEreignis) (graph : SpeicherGraph Zelle Int)
    (secret : oeffentlich (E.etiketten.frage a.question) = false) :
    QuellzustandGleich E { s.antwort a with graph := graph } s :=
  ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl,
    fun c => quellAntwortSicht_geheimeAnkunft E s c a secret⟩

/-- The firmware handoff can transfer a live capability at a secret endpoint. -/
theorem quellAussengriffHandoff_erfuellbar :
    ∃ (p : Fragment) (platform : Plattform) (start : AussenStart) (row : FirmwareZeile)
      (abi : DienstAbi) (slot : Nat) (griff : Handle) (nach : Sicherheit.Buchung Zelle),
      oeffentlich ((p.einheit platform).etiketten.endpunkt row.endpunkt) = false ∧
      ladeAussengriff platform start row abi slot .invoke .leer = some (griff, nach) ∧
      nach.aussengriff eintritt griff .invoke := by
  let p : Fragment := { Fragment.leer with geheimeEndpunkte := [(.firmware "bios")] }
  let griff : Handle := ⟨0, ⟨⟨(.firmware "bios"), 0⟩, 0⟩, [.invoke]⟩
  let start : AussenStart := ⟨0, fun _ => none, [], fun _ => none,
    ⟨fun _ => ⟨0, true, true, [7], fun _ => 0⟩,
      fun e i => if e = (.firmware "bios") ∧ i = 0 then some griff else none, fun _ _ => none⟩⟩
  let nach : Sicherheit.Buchung Zelle :=
    { Sicherheit.Buchung.leer with
      aussengriff := fun c g r => False ∨ (c = eintritt ∧ g = griff ∧ r = .invoke) }
  have admitted : FirmwareZeile(.firmware "bios")Services.zugelassen Plattform.x86_64.katalog ⟨0⟩ := by
    refine ⟨?_, rfl⟩
    simp only [Katalog.enthaelt, Plattform.katalog, Plattform.zeilen, Plattform.endpunkte,
      FirmwareZeile.endpunkt, List.map_cons, List.mem_append, List.mem_cons, eq_self, or_true, true_or]
  have onSlot : start.outside.channels (.firmware "bios") 0 = some griff := rfl
  have valid : start.outside.gueltig (.firmware "bios") ⟨griff, .invoke⟩ = true := rfl
  have bound : FirmwareZeile(.firmware "bios")Services.zugelassen Plattform.x86_64.katalog ⟨0⟩ ∧
      griff.channel = 0 ∧ start.outside.gueltig (.firmware "bios") ⟨griff, .invoke⟩ = true :=
    ⟨admitted, rfl, valid⟩
  refine ⟨p, .x86_64, start, (.firmware "bios")Services, ⟨0⟩, 0, griff, nach,
    pegel_secret_verborgen, ?_, Or.inr ⟨rfl, rfl, rfl⟩⟩
  simp only [ladeAussengriff, FirmwareZeile.endpunkt, onSlot, Option.bind_some,
    if_pos bound] <;> rfl

private theorem quellVergleich_privat (p : Fragment) (platform : Plattform) (f : Befehl)
    (privat : f.Privat) (flow : RegelFluss (p.einheit platform) f) :
    RegelNIPflicht (p.einheit platform) f := by
  cases familie : f.familie with
  | skalar => exact regelNIPflichtCore_voll (skalarNI p platform f familie flow)
  | kontrollfluss => exact regelNIPflichtCore_voll (kontrollflussNI p platform f familie flow)
  | aufrufSchleife => exact regelNIPflichtCore_voll (aufrufSchleifeNI p platform f familie flow)
  | aggregat => exact regelNIPflichtCore_voll (aggregatNI p platform f familie flow)
  | text => exact regelNIPflichtCore_voll (textNI p platform f familie flow)
  | variante => exact regelNIPflichtCore_voll (varianteNI p platform f familie flow)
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
      exact regelNIPflichtCore_voll (zugriffFormNI p platform z (flow.2 _))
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
    | antwort a => exact antwort p platform compared.core predictor t (.antwort a) spur step trivial coupled
    | interrupt a => exact interruptNI p platform compared.core predictor t (.interrupt a) spur step trivial coupled
    | absturz => exact absturzNI p platform compared.core predictor t .absturz spur step trivial coupled
    | iommu _ _ => exact (Lauf.ohneIommu _ left rfl step).elim

theorem quellVergleichslauf_zusammensetzen
    (spur : QuellVergleichSpurAussage) (lauf : QuellVergleichAntwortLaufAussage) :
    QuellVergleichslaufAussage :=
  ⟨quellVergleichsgrundlageAussage_beweis, spur, lauf⟩

end Gabbro.Core.Beobachtung
