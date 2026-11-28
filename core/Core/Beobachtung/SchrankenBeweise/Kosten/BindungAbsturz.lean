module

public import Core.Beobachtung.SchrankenBeweise.BindungKosten
public import Core.Beobachtung.SchrankenBeweise.Kosten.Fenster
import Core.Ziel.Korrektheit.Beweise.BildGueltig

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-- A loaded run with a crash offer at every cut accrues one global tick per cut. -/
private theorem laufkostenAbsturz {P : Plattform} {u : UnitMitSchranken}
    (ρ : Lauf (einheitMitSchranken P u))
    (offer : ∀ t, AbsturzAngeboten (einheitMitSchranken P u).katalog ρ.hw t)
    (loaded : ∃ s, ρ.zeit.zustand 0 = some s) :
    ∀ t, (∃ s, ρ.zeit.zustand t = some s) ∧ Laufkosten ρ 0 t = t := by
  intro t
  induction t with
  | zero => exact ⟨loaded, rfl⟩
  | succ t ih =>
    obtain ⟨⟨s, cut⟩, costs⟩ := ih
    obtain ⟨next, tick, atNext, _⟩ := absturz_am_schnitt cut (offer t)
    refine ⟨⟨next, atNext⟩, ?_⟩
    rw [laufkosten_schritt_besetzt tick, costs]

/-- With an empty boot grant every bound source can load under any memory
    ceiling. The selected persistence row permits a crash at each subsequent cut. -/
theorem bindungLaufkostenAbsturz (P : Plattform) (u : UnitMitSchranken) :
    let E := einheitMitSchranken P u
    ∃ (h : Umgebung) (ρ : Lauf E), Laeufe E h ρ ∧ ∀ t, Laufkosten ρ 0 t = t := by
  let E := einheitMitSchranken P u
  let p := fragment .unit u.baum
  let bounds := schrankenAusDeklaration u.deklaration
  obtain ⟨h, hw, hardware, fair⟩ := katalog_nichtLeer E.katalog P.katalog_wohlgeformt
  have img : E.bild.gueltig E.katalog.plattform.ziel :=
    Ziel.Korrektheit.bildGueltig_einheitVon P u.baum
  obtain ⟨s, start, empty⟩ := zulStart_leer_erfuellbar hardware img
  have fits : startRegionVoll E.schranken.speicher s = false := startRegionVoll_leer _ empty
  have loaded : E.laden s (h.lade E.bild) = some (I.startzustand E s).2 := by
    change (p.einheit P bounds).laden s (h.lade (p.einheit P bounds).bild) =
      some (I.startzustand (p.einheit P bounds) s).2
    rw [p.laden_ideal P bounds hardware start]
    exact congrArg Except.toOption (I.start_ok (p.einheit P bounds) fits)
  have persistence : E.katalog.enthaelt .persistence :=
    List.mem_append_right _ (List.mem_cons_self)
  let repeating : HwLauf :=
    { hw with angebot := fun t => { hw.angebot t with crash := true } }
  have conformance : repeating.konform E.katalog h := by
    refine ⟨fair.politik, fun t => ?_⟩
    have valid := fair.gueltig t
    exact ⟨valid.1, valid.2.1, valid.2.2.1, valid.2.2.2.1, fun _ => persistence⟩
  obtain ⟨ρ, run, sameStart, sameHw⟩ := lauf_mit_hw E hardware start conformance fits
  have offer (t : Nat) : AbsturzAngeboten E.katalog ρ.hw t := by
    rw [sameHw]
    exact ⟨persistence, rfl⟩
  have initial := run.anfang
  rw [sameStart] at initial
  exact ⟨h, ρ, run, fun t => (laufkostenAbsturz ρ offer ⟨_, initial.trans loaded⟩ t).2⟩

/-- A finite lifetime ceiling is incompatible with the global KH obligations
    on any bound source. The cost of the crash tick is global. -/
theorem bindungGlobalKosten_falsch (P : Plattform) (u : UnitMitSchranken) {k : Nat}
    (bound : u.deklaration.kosten = some k) :
    ¬ KHPflichten (einheitMitSchranken P u) := by
  intro duties
  obtain ⟨_, ρ, run, costs⟩ := bindungLaufkostenAbsturz P u
  have next := (b8_kh_aus_pflichten duties run).2 (k + 1) k
    ((einheitMitSchranken_kosten P u).trans bound)
  rw [costs] at next
  exact (Nat.not_succ_le_self k) next

/-- The unconditional pinned binding requires global KH for finite ceilings. -/
theorem schrankenbindungOffen_falsch : ¬ SchrankenbindungOffenAussage := by
  intro bindung
  let u : UnitMitSchranken :=
    ⟨⟨[], .done⟩, { Schrankendeklaration.leer with kosten := some 0 }⟩
  exact bindungGlobalKosten_falsch .x86_64 u rfl
    ⟨khStart_aus_bindung _ _, bindung.1 _ _, (bindung.2.2.2.2.1 _ _).1⟩

/-- Replacing the global bounds line with finite per-window acceptance would
    require admitted runs of those units to meet the existing global bounds. -/
def EndlicheKostenAkzeptanzAussage : Prop :=
  ∀ (P : Plattform) (u : UnitMitSchranken) (tab : KostenTabelle)
    (z : Wirkungsklasse → KlassenKostenzeile),
    EndlichAkzeptiertAussage P u tab z →
    ∀ {h : Umgebung} {ρ : Lauf (einheitMitSchranken P u)},
      Laeufe (einheitMitSchranken P u) h ρ → ImSchranken (einheitMitSchranken P u) ρ

/-- Crashes can exhaust every finite lifetime ceiling, independently of any
    bound on ordinary execution within a crash-free window. -/
theorem bindungImSchranken_falsch (P : Plattform) (u : UnitMitSchranken) {K : Nat}
    (finite : u.deklaration.kosten = some K) :
    ∃ h ρ, Laeufe (einheitMitSchranken P u) h ρ ∧ ¬ ImSchranken (einheitMitSchranken P u) ρ := by
  obtain ⟨h, ρ, run, costs⟩ := bindungLaufkostenAbsturz P u
  refine ⟨h, ρ, run, ?_⟩
  intro valid
  have bound := valid.2.1 (K + 1) K ((einheitMitSchranken_kosten P u).trans finite)
  rw [costs] at bound
  exact (Nat.not_succ_le_self K) bound

theorem endlicheKostenAkzeptanz_falsch : ¬ EndlicheKostenAkzeptanzAussage := by
  intro korrekt
  obtain ⟨u, _, _, akzeptiert, finite, _, _, _, _, _⟩ := leeresMain_kostenschaetzer_erfuellbar
  obtain ⟨_, _, run, exceeded⟩ := bindungImSchranken_falsch .x86_64 u finite
  exact exceeded (korrekt .x86_64 u [] Wirkungsklasse.kostenZeile akzeptiert run)

end Gabbro.Core.Beobachtung
