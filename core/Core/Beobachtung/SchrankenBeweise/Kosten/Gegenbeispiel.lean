module

public import Core.Beobachtung.SchrankenBeweise.KostenEndlichBeweise
import Core.Ast.LowLevel.Proofs.EnvironmentSatisfiability
import Core.Sicherheit.Praefix
import Core.Sicherheit.Laufkonstruktion

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

private def leeresMain : Ast.Unit :=
  ⟨[], .step
    (.function mainName mainName_direct [] none
      (fun _ mem => (List.not_mem_nil mem).elim) none (.braces .done)
      List.nodup_nil (fun h => nomatch h) none)
    .done⟩

private def nullKosten : UnitMitSchranken :=
  ⟨leeresMain, { Schrankendeklaration.leer with kosten := some 0 }⟩

private def nullZeile (_ : Wirkungsklasse) : KlassenKostenzeile := ⟨0, none⟩

private theorem nullKosten_akzeptiert :
    EndlichAkzeptiertAussage .x86_64 nullKosten [(mainName, 0)] nullZeile := by
  refine ⟨?_, rfl⟩
  let p := fragment .unit leeresMain
  have code : p.code =
      [.definiere mainName [] none 0 3 false [] none, .blockEnde 0, .rueckVoid, .starte mainName, .ende] :=
    rfl
  have privat : ∀ b ∈ p.code, b.Privat := by
    intro b mem
    rw [code] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with same | same | same | same | same <;> cases same
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
  have guard : ∀ b ∈ p.code, ∀ frame, b.guard frame = none := by
    intro b mem
    rw [code] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with same | same | same | same | same <;> cases same <;> intro _ <;> rfl
  obtain ⟨⟨katalog, regeln, aussen, fluss, _, wartefrei, domaenen⟩, klauseln, waechter⟩ :=
    p.akzeptiert_ohne_bedarf .x86_64 rfl privat guard
  let equivalent (η : I.Lauf (einheitMitSchranken .x86_64 nullKosten)) :
      I.Lauf (p.einheit .x86_64) :=
    ⟨η.start, η.umgebung, η.hw, η.zeit, η.belegt⟩
  refine ⟨⟨katalog, regeln, ⟨aussen.1, aussen.2.1, ?_⟩, fluss,
    schrankenLokal_leer rfl rfl rfl, wartefrei, domaenen⟩, ?_, ?_, ?_, ?_⟩
  · intro η lauf t a spur tick ok
    exact aussen.2.2 (equivalent η) lauf t a spur tick ok
  · intro η lauf
    exact klauseln (equivalent η) lauf
  · intro η lauf t op args need
    exact waechter.1 (equivalent η) lauf t op args need
  · intro η lauf t
    exact waechter.2.1 (equivalent η) lauf t
  · intro η lauf t l owner held
    exact waechter.2.2 (equivalent η) lauf t l owner held

/-- The finite checker accepts the zero estimate from the supplied cost table
    and class rows, but the first source instruction already costs a tick. -/
private theorem nullKosten_lauf :
    let E := einheitMitSchranken .x86_64 nullKosten
    ∃ (ρ : Lauf E) (b : Befehl) (vor nach : Zustand),
      Laeufe E (Hosted.umgebung []) ρ ∧
      ρ.zeit.zustand 0 = some vor ∧ E.system.kopf vor eintritt = some b ∧
      ρ.zeit.spur 0 = some (.kontext eintritt (), ⟨[], []⟩) ∧ ρ.zeit.zustand 1 = some nach := by
  let p := fragment .unit leeresMain
  let bounds := schrankenAusDeklaration nullKosten.deklaration
  let E := einheitMitSchranken .x86_64 nullKosten
  let H := Hosted.umgebung []
  let hw := Hosted.hardware []
  have hardware : Hardware E.katalog H := Hosted.erlaubt []
  obtain ⟨s, zul⟩ := zulStart_erfuellbar hardware Sicherheit.Laufkonstruktion.bild_gueltig
  obtain ⟨k, assigned⟩ := zul.2.2.1 0 (Nat.zero_lt_succ _)
  have kZero : k = 0 := Nat.lt_one_iff.mp (zul.2.2.2.1 0 k assigned).2
  subst k
  let vor := (I.startzustand E s).2
  have loaded : E.laden s (H.lade E.bild) = some vor := by
    change (p.einheit .x86_64 bounds).laden s (H.lade (p.einheit .x86_64 bounds).bild) = some vor
    rw [p.laden_ideal .x86_64 bounds hardware zul]
    rfl
  have ready : KannSchreiten hw 0 eintritt vor := by
    refine ⟨0, rfl, ?_, rfl⟩
    change (if some 0 = s.assignment 0 then some eintritt else none) = some eintritt
    rw [assigned, if_pos rfl]
  obtain ⟨b, head, priv⟩ : ∃ b, E.system.kopf vor eintritt = some b ∧ b.Privat :=
    ⟨_, rfl, Or.inl rfl⟩
  let nach := b.maschinennach eintritt vor (b.nach eintritt vor)
  let event : SchrittWahl PUnit × SchrittSpur Zelle Int := (.kontext eintritt (), ⟨[], []⟩)
  have step : Lauffolge E hw 0 (some vor) event (some nach) :=
    .schritt (.kontext rfl ready
      ⟨b, head, (b.impl_privat priv eintritt vor () [_] (b.nach eintritt vor)).2 ⟨rfl, rfl⟩⟩
      (b.vollzug E.einrichtung 0 eintritt vor priv))
  obtain ⟨zeit, first, tick, last⟩ := Sicherheit.schritt_erfuellbar step
  let ρ : Lauf E := ⟨s, hw, zeit⟩
  exact ⟨ρ, b, vor, nach, ⟨hardware, Hosted.konform [], zul, first.trans loaded.symm⟩,
    first, head, tick, last⟩

private theorem nullKosten_segment {ρ : Lauf (einheitMitSchranken .x86_64 nullKosten)}
    (tick : ρ.zeit.spur 0 = some (.kontext eintritt (), ⟨[], []⟩)) :
    EintrittSegmentAussage .x86_64 nullKosten ρ 0 1 ∧ Kontextkosten ρ eintritt 0 (1 - 0) = 1 := by
  constructor
  · refine ⟨Nat.zero_lt_succ _, ?_, Or.inl rfl⟩
    intro t _ upper spurv
    have zero := Nat.lt_one_iff.mp upper
    subst t
    rw [tick]
    intro eq
    cases (congrArg Prod.fst (Option.some.inj eq))
  · simp only [Kontextkosten, I.zaehle, tick, Nat.sub_zero, Nat.add_zero, Nat.zero_add, decide_true,
      if_true]

/-- The old checker lets a zero estimate cover a nonempty crash-free entry. -/
theorem kostenSchaetzerKorrekt_falsch : ¬ KostenSchaetzerKorrektAussage := by
  intro korrekt
  obtain ⟨ρ, _, _, _, run, _, _, tick, _⟩ := nullKosten_lauf
  obtain ⟨segment, one⟩ := nullKosten_segment tick
  have bound := (korrekt .x86_64 nullKosten [(mainName, 0)] nullZeile 0
    nullKosten_akzeptiert rfl run).2 0 1 segment
  exact Nat.not_succ_le_zero _ (one ▸ bound)

/-- The finite KH duties fail at the first cut after the loader as well. -/
theorem gebundenKHEndlich_falsch : ¬ GebundenKHEndlichAussage := by
  intro korrekt
  obtain ⟨ρ, _, _, _, run, _, _, tick, _⟩ := nullKosten_lauf
  obtain ⟨segment, one⟩ := nullKosten_segment tick
  have bound := ((korrekt .x86_64 nullKosten [(mainName, 0)] nullZeile nullKosten_akzeptiert
    run).2 0 1 segment 1 (Nat.zero_le _) (Nat.le_refl _)).1 0 rfl
  exact Nat.not_succ_le_zero _ (one ▸ bound)

/-- The pinned conjunction entails the refuted estimator statement. -/
theorem kostenEndlichWurzel_falsch : ¬ KostenEndlichWurzelAussage :=
  fun root => kostenSchaetzerKorrekt_falsch root.2.1

end Gabbro.Core.Beobachtung
