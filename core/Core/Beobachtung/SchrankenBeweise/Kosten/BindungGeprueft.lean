module

public import Core.Beobachtung.SchrankenBeweise.SchrankenSpielraum
public import Core.Beobachtung.SchrankenBeweise.Ressourcen.Maschinengrenzen

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-- The declaration line supplies the global cost and hold duties. The elaborated
    machine enforces declared stack and memory ceilings at load and at every cut. -/
def SchrankenbindungGeprueftAussage : Prop :=
  ∀ (P : Plattform) (u : UnitMitSchranken),
    pruefeSchrankenSpielraum u.deklaration Wirkungsklasse.kostenZeile = true →
    let E := einheitMitSchranken P u
    KHPflichten E ∧ ZeitPflichten E ∧ DurchlaufPflichten E ∧ RessourcenPflichten E ∧
      (∀ f, Annahme.RegelSchranken E f) ∧
      ∀ {h : Umgebung} {ρ : Lauf E}, Laeufe E h ρ → ImSchranken E ρ

theorem schrankenbindungGeprueft : SchrankenbindungGeprueftAussage := by
  intro P u ok
  let E := einheitMitSchranken P u
  let p := fragment .unit u.baum
  let bounds := schrankenAusDeklaration u.deklaration
  have khRule := bindungKH_geprueft P u ok
  have kh : KHPflichten E := ⟨khStart_aus_bindung P u, khRule.1, khRule.2⟩
  have time : ZeitPflichten E :=
    ⟨zeitStart_aus_bindung P u, bindungZeitRegel P u, bindungZeitProtokoll P u⟩
  have passes : DurchlaufPflichten E :=
    ⟨durchlaufStart, bindungDurchlaufRegel P u, bindungDurchlaufProtokoll P u⟩
  have resources : RessourcenPflichten E := ressourcenschutz P p bounds
  refine ⟨kh, time, passes, resources, ressourcenschutz_regelSchranken P p bounds, ?_⟩
  intro h ρ run
  obtain ⟨hold, cost⟩ := b8_kh_aus_pflichten kh run
  have limits := b9_b21_aus_pflichten resources run
  refine b8_abschluss_imSchranken.mp
    ⟨⟨hold, cost, durchlauf_aus_pflichten passes run, ?_⟩,
      fun t s cut => (limits t s cut).2, fun t s cut => (limits t s cut).1⟩
  intro t s cut c mark member
  exact (List.not_mem_nil member).elim

/-- The checker line and finite stack and memory ceilings hold jointly. -/
theorem schrankenbindungGeprueft_erfuellbar :
    ∃ u : UnitMitSchranken,
      pruefeSchrankenSpielraum u.deklaration Wirkungsklasse.kostenZeile = true ∧
      u.deklaration.stapel = some 1 ∧ u.deklaration.speicher = some 0 := by
  exact ⟨⟨⟨[], .done⟩, { Schrankendeklaration.leer with stapel := some 1, speicher := some 0 }⟩,
    rfl, rfl, rfl⟩

end Gabbro.Core.Beobachtung
