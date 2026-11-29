module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Seq.KostenRestBandAbschluss
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Seq.SeqLiftUnitHebung
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Seq.SeqLiftUnitHilfe
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Seq.SeqLiftNamed
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.SequenziellerRahmen
public import Core.Beobachtung.SchrankenBeweise.Kosten.FensterSchritt

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The three sequential tick obligations share one proof: a loaded tick of a
    sequential class either ends its frame or advances by one instruction with
    the same owner and counters. The named band supplies the released row at
    every position with a successor; the generated end instruction ends the
    frame and is paid from its own positive row. -/
private theorem kostenRestSequentiell_aus (h : SeqBracedHebung) (art : KostenTaktart)
    (seqOf : ∀ {b : Befehl}, kostenTaktart b = art → sequentialArt b) :
    kostenRestTaktPflicht art := by
  intro P u tab z E accepted estimate hinh ρ run t c s after b tick good ordered installed tacticEq
  intro rest budget
  have seq : sequentialArt b := seqOf tacticEq
  obtain ⟨active, outcome⟩ := KostenEigentakt.sequenziellerRahmen tick seq estimate
  have band : ∀ (depth : Nat) {rows : List (Option KostenRestOrt)},
      unitRestProfil u.baum depth = some rows → SeqBandNamed (programm u.baum).code rows := by
    intro depth rows profile
    exact unitRestProfil_seqNamed h profile
  by_cases pcBound : (s.lokal c).pc + 1 < (programm u.baum).code.length
  · exact kostenRestAbnahme_seqBandNamed
      (band := band)
      outcome active budget tick.kopf seq pcBound
  · have bEnde : b = Befehl.ende :=
      programm_letzte_ist_ende u.baum tick.kopf pcBound
    obtain ⟨spurv, seen⟩ := tick.spur
    have haltOrEq : ¬ (after.lokal c).Aktiv ∨
        after.lokal c = Befehl.ende.uebertrag (s.lokal c) s.regionLive 0 :=
      kostenUebertrag_imTakt (b := b)
        (proposed := Befehl.ende.uebertrag (s.lokal c) s.regionLive 0)
        tick.erster tick.letzter seen tick.kopf (by
          intro value
          rw [bEnde]
          rfl)
    have halted : ¬ (after.lokal c).Aktiv := by
      rcases haltOrEq with stopped | equal
      · exact stopped
      · rw [equal]
        exact ende_uebertrag_nichtAktiv (s.lokal c) s.regionLive 0
    exact kostenRestAbnahme_seqEnde halted active budget

theorem kostenRestLinear_aus (h : SeqBracedHebung) : KostenRestLinearAussage :=
  kostenRestSequentiell_aus h .linear (by
    intro b art
    exact Or.inr (Or.inl art))

theorem kostenRestZuweisung_aus (h : SeqBracedHebung) : KostenRestZuweisungAussage :=
  kostenRestSequentiell_aus h .zuweisung (by
    intro b art
    exact Or.inl art)

theorem kostenRestZugriff_aus (h : SeqBracedHebung) : KostenRestZugriffAussage :=
  kostenRestSequentiell_aus h .zugriff (by
    intro b art
    exact Or.inr (Or.inr art))

/-- The statement-level lifting discharges the corrected unit premise: a good
    oracle and the estimator's body cost are exactly the arguments the braced
    lift takes. -/
theorem seqBracedHebung_ausNamed : SeqBracedHebung := by
  unfold SeqBracedHebung
  intro result before oracle gut owner tree pc tail cost hcost rows profile
  exact bracedRestProfil_seqNamed oracle gut owner tree pc tail cost hcost profile

theorem kostenRestZuweisung : KostenRestZuweisungAussage :=
  kostenRestZuweisung_aus seqBracedHebung_ausNamed

theorem kostenRestLinear : KostenRestLinearAussage :=
  kostenRestLinear_aus seqBracedHebung_ausNamed

theorem kostenRestZugriff : KostenRestZugriffAussage :=
  kostenRestZugriff_aus seqBracedHebung_ausNamed

end Gabbro.Core.Beobachtung
