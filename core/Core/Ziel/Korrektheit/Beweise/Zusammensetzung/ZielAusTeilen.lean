module

public import Core.Ziel.Korrektheit.Beweise2.ZielAusTeilen
public import Core.Ziel.Korrektheit.Beweise.Zusammensetzung.BegleitZusammensetzung
import Core.Ziel.Korrektheit.Beweise2.ZugriffSchrittExistiert

@[expose] public section

namespace Gabbro.Core.Ziel.Korrektheit

open Gabbro.Core

/-- Admission, acceptance, hardware fairness and crash-free reinstatement hold jointly,
    and the ideal run matches in that environment. -/
theorem FairSimMitRueckkehrAussage.erfuellbar (P : Katalog.Plattform) :
    ∃ (t : Ast.Unit) (H : Katalog.Umgebung) (ρ : Maschine.Lauf (einheitVon P t)),
      Ast.Semantik.zugelassen P Ast.Category.unit t ∧ Annahme.Akzeptiert (einheitVon P t) ∧
      Maschine.Laeufe (einheitVon P t) H ρ ∧ Katalog.FairLaeufe (einheitVon P t).katalog H ρ.hw ∧
      Maschine.VerdraengungKehrtZurueckAbsturzfrei ρ ∧
      ∃ η : Maschine.I.Lauf (einheitVon P t),
        Maschine.I.Laeufe (einheitVon P t) η ∧ η.umgebung = H ∧
        Maschine.I.Sim (einheitVon P t) ρ η ∧ ∀ c, ¬ Maschine.I.Haengt (einheitVon P t) ρ η c := by
  have admitted := trivialUnit_zugelassen P
  have accepted := trivialUnit_akzeptiert P
  obtain ⟨H, ρ, run, fair, _, returned⟩ := einheitVon_fair_lauf_erfuellbar P trivialUnit accepted
  obtain ⟨η, valid, env, sim, progress⟩ := fairSim_mitRueckkehr P trivialUnit admitted accepted H ρ run
  exact ⟨trivialUnit, H, ρ, admitted, accepted, run, fair, returned.absturzfrei,
    η, valid, env, sim, progress fair returned.absturzfrei⟩


end Gabbro.Core.Ziel.Korrektheit
