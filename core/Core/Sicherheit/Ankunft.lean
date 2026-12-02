/-
  File:      core/Core/Sicherheit/Ankunft.lean
  Subject:   ARRIVAL HISTORY OF A RUN (finding F6/F8 follow-up, PERFECT-MODEL §4).
              Every answer in a run state arrived at its own cut through an arrival
              transition, with provenance from an issued question of its own context:
              arrivals are the only transitions that append answers, every other
              transition keeps the arrived answers and never drops an issued question,
              and the loader starts with no answers. The induction below maintains
              exactly this over the run's ticks, from the loader (`GrenzenSicher.laden`,
              which starts with no answers) and the arrival offer (`AntwortAngeboten`:
              the arrival cut and the provenance question). Crash recovery keeps both
              ledgers, arrivals keep the questions, and context steps keep the answers.
-/
module

public import Core.Sicherheit.Grenzen

@[expose] public section

namespace Gabbro.Core.Sicherheit

open Maschine Katalog

variable {L Ort Wert Raum Lok Grund Bedingung Wahl Form : Type} [DecidableEq L]
variable {E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form}

/-- A protocol action never changes the arrived answers: only the form part owns
    the shared ledgers, and the machine part touches locks, cores, questions and
    counters. -/
theorem fuehrtAus_antworten_gleich {e : Einrichtung L Ort Wert Raum Lok Grund Bedingung}
    {t : Nat} {c : Kontext} {s u : Zustand L Ort Wert Raum Lok Grund}
    {a : Aktion L Bedingung} {sperren : List (Speicher.Etikett Ort Wert)}
    {ereignisse : List Ereignis} {v : Zustand L Ort Wert Raum Lok Grund}
    (schritt : FuehrtAus e t c s u a sperren ereignisse v) :
    v.antworten = u.antworten := by
  cases schritt with
  | intern => rfl
  | warte _ => rfl
  | sperre _ _ => rfl
  | frage _ => rfl
  | verbrauche _ => rfl
  | rueckkehr _ _ => rfl
  | starte _ => rfl
  | verbinde _ _ => rfl
  | beende _ => rfl
  | wechsle _ _ _ _ => rfl
  | maskiere _ _ => rfl
  | prioritaet _ => rfl
  | sende _ _ _ => rfl
  | leite _ _ _ => rfl
  | ruecknahmeAbschliessen _ => rfl

/-- A protocol action never drops an issued question: only the question action extends
    the ledger, and it keeps every earlier question. -/
theorem fuehrtAus_fragen_mem {e : Einrichtung L Ort Wert Raum Lok Grund Bedingung}
    {t : Nat} {c : Kontext} {s u : Zustand L Ort Wert Raum Lok Grund}
    {a : Aktion L Bedingung} {sperren : List (Speicher.Etikett Ort Wert)}
    {ereignisse : List Ereignis} {v : Zustand L Ort Wert Raum Lok Grund}
    (schritt : FuehrtAus e t c s u a sperren ereignisse v) {q : FrageEreignis}
    (mem : q ∈ u.fragen) : q ∈ v.fragen := by
  cases schritt with
  | intern => exact mem
  | warte _ => exact mem
  | sperre _ _ => exact mem
  | frage _ => exact List.mem_append_left _ mem
  | verbrauche _ => exact mem
  | rueckkehr _ _ => exact mem
  | starte _ => exact mem
  | verbinde _ _ => exact mem
  | beende _ => exact mem
  | wechsle _ _ _ _ => exact mem
  | maskiere _ _ => exact mem
  | prioritaet _ => exact mem
  | sende _ _ _ => exact mem
  | leite _ _ _ => exact mem
  | ruecknahmeAbschliessen _ => exact mem

/-- A consumption step advances only its own counter: every other context keeps
    its count. -/
theorem fuehrtAus_verbrauche_andere {e : Einrichtung L Ort Wert Raum Lok Grund Bedingung}
    {t : Nat} {c : Kontext} {s u : Zustand L Ort Wert Raum Lok Grund}
    {a : AntwortEreignis} {v : Zustand L Ort Wert Raum Lok Grund}
    (schritt : FuehrtAus e t c s u (.verbrauche a) [] [] v) {d : Kontext}
    (hne : d ≠ c) : v.verbraucht d = u.verbraucht d := by
  cases schritt with
  | verbrauche _ =>
    show (Function.update (u.verbraucht) c (u.verbraucht c + 1)) d = u.verbraucht d
    exact Function.update_of_ne (Ne.symm hne) _ _

/-- A full context step keeps the arrived answers. -/
theorem fuehrtSchrittAus_antworten_gleich {e : Einrichtung L Ort Wert Raum Lok Grund Bedingung}
    {t : Nat} {c : Kontext} {s u : Zustand L Ort Wert Raum Lok Grund}
    {plan : SchrittPlan L Ort Wert Bedingung} {spur : SchrittSpur Ort Wert}
    {nach : Zustand L Ort Wert Raum Lok Grund}
    (aus : FuehrtSchrittAus e t c s u plan spur nach) :
    nach.antworten = s.antworten := by
  obtain ⟨rahmen, _, _, v, aktion, _, zustand⟩ := aus
  have h1 : nach.antworten = v.antworten := by rw [zustand]
  have h2 : v.antworten = u.antworten := fuehrtAus_antworten_gleich aktion
  have h3 : u.antworten = s.antworten := rahmen.antworten
  exact h1.trans (h2.trans h3)

/-- A full context step never drops an issued question. -/
theorem fuehrtSchrittAus_fragen_mem {e : Einrichtung L Ort Wert Raum Lok Grund Bedingung}
    {t : Nat} {c : Kontext} {s u : Zustand L Ort Wert Raum Lok Grund}
    {plan : SchrittPlan L Ort Wert Bedingung} {spur : SchrittSpur Ort Wert}
    {nach : Zustand L Ort Wert Raum Lok Grund}
    (aus : FuehrtSchrittAus e t c s u plan spur nach) {q : FrageEreignis}
    (mem : q ∈ s.fragen) : q ∈ nach.fragen := by
  obtain ⟨rahmen, _, _, v, aktion, _, zustand⟩ := aus
  have h1 : q ∈ u.fragen := rahmen.fragen ▸ mem
  have h2 : q ∈ v.fragen := fuehrtAus_fragen_mem aktion h1
  have h3 : nach.fragen = v.fragen := by rw [zustand]
  exact h3 ▸ h2

/-- Every answer in a run state arrived at its own cut with provenance from an
    issued question. -/
def AntwortHerkunft (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (ρ : Lauf E) : Prop :=
  ∀ (t : Nat) (s : Zustand L Ort Wert Raum Lok Grund), ρ.zeit.zustand t = some s →
    ∀ a ∈ s.antworten, a.cut < t ∧ ∃ q, q ∈ s.fragen ∧ a.zu q

/-- The arrival history holds for every machine run: answers arrive only through
    arrival transitions (which record the arrival cut and the provenance question),
    every other transition keeps the answers and the questions, and the loader
    starts with no answers. -/
theorem antwort_herkunft (grenzen : GrenzenSicher E) (H : Umgebung) (ρ : Lauf E)
    (lauf : Maschine.Laeufe E.maschine H ρ) : AntwortHerkunft E ρ := by
  intro t
  induction t with
  | zero =>
    intro s anfang a mem
    have gel := grenzen.laden H ρ.start s lauf.1 lauf.2.2.1 (lauf.anfang.symm.trans anfang)
    rw [gel.2.2.2.1] at mem
    exact (List.not_mem_nil mem).elim
  | succ t ih =>
    intro s nachher a mem
    cases ρ.zeit.takt t with
    | wartet _label gleich _pause =>
      have vorher := ih s (gleich.symm.trans nachher) a mem
      exact ⟨Nat.lt_succ_of_lt vorher.1, vorher.2⟩
    | schritt _label step =>
      rw [nachher] at step
      cases vorher : ρ.zeit.zustand t with
      | none =>
        rw [vorher] at step
        cases step
      | some vor =>
        rw [vorher] at step
        cases step with
        | schritt h =>
          cases h with
          | kontext _ _ _ aus =>
            have hant : s.antworten = vor.antworten :=
              fuehrtSchrittAus_antworten_gleich aus
            rw [hant] at mem
            obtain ⟨hcut, q, hq, hzu⟩ := ih vor vorher a mem
            exact ⟨Nat.lt_succ_of_lt hcut, q,
              fuehrtSchrittAus_fragen_mem aus hq, hzu⟩
          | antwort _ schritt =>
            obtain ⟨angebot, _, _, ziel⟩ := schritt
            obtain ⟨neu, hneu, hschnitt, q, hq, hzu⟩ :
                ∃ neu : AntwortEreignis, s.antworten = vor.antworten ++ [neu] ∧
                  neu.cut = t ∧ ∃ q ∈ vor.fragen, neu.zu q := by
              refine ⟨_, ?_, angebot.1, ?_⟩
              · rw [ziel]
                exact (Zustand.antwort_global vor _).1
              · obtain ⟨q₀, hq₀, _, hzu₀⟩ := angebot.2.2.2.1
                exact ⟨q₀, hq₀, hzu₀⟩
            have hfragen : s.fragen = vor.fragen := ziel ▸ rfl
            rw [hneu] at mem
            rcases List.mem_append.mp mem with vorMem | neuMem
            · obtain ⟨hcut, q, hq, hzu⟩ := ih vor vorher a vorMem
              exact ⟨Nat.lt_succ_of_lt hcut, q, hfragen ▸ hq, hzu⟩
            · have heq : a = neu := List.mem_singleton.mp neuMem
              subst heq
              have hct : a.cut < t + 1 := by omega
              exact ⟨hct, q, hfragen ▸ hq, hzu⟩
          | interrupt _ schritt =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, ziel⟩ := schritt
            have hant : s.antworten = vor.antworten := ziel ▸ rfl
            have hfragen : s.fragen = vor.fragen := ziel ▸ rfl
            rw [hant] at mem
            obtain ⟨hcut, q, hq, hzu⟩ := ih vor vorher a mem
            exact ⟨Nat.lt_succ_of_lt hcut, q, hfragen ▸ hq, hzu⟩
          | absturz schritt =>
            obtain ⟨_, ziel⟩ := schritt.genau
            have hant : s.antworten = vor.antworten := ziel ▸ rfl
            have hfragen : s.fragen = vor.fragen := ziel ▸ rfl
            rw [hant] at mem
            obtain ⟨hcut, q, hq, hzu⟩ := ih vor vorher a mem
            exact ⟨Nat.lt_succ_of_lt hcut, q, hfragen ▸ hq, hzu⟩
          | iommu dma =>
            have hant : s.antworten = vor.antworten := by rw [dma.frame]
            have hfragen : s.fragen = vor.fragen := by rw [dma.frame]
            rw [hant] at mem
            obtain ⟨hcut, q, hq, hzu⟩ := ih vor vorher a mem
            exact ⟨Nat.lt_succ_of_lt hcut, q, hfragen ▸ hq, hzu⟩

end Gabbro.Core.Sicherheit
