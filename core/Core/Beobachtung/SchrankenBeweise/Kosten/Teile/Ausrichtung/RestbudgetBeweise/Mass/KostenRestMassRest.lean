/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/KostenRestMassRest.lean
  Subject:   Local residual-budget debit at a measure check, given that the
             active layer is not the last one.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.KostenRestMassFinal
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetSchritt

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- At a reached measure check whose active layer is not the last one, the
    installed residual budget drops by at least one tick. -/
theorem kostenRestAbnahme_pruefeMass_ausTiefe {P : Plattform} {u : UnitMitSchranken}
    {h : Umgebung} {ρ : Lauf (einheitMitSchranken P u)}
    {t : Nat} {c : Kontext} {s after : Zustand} {slot : Nat}
    (tick : KostenEigentakt ρ t c s after (.pruefeMass slot))
    (nodup : ((alleFunktionen u.baum.2).map Subtype.val).Nodup)
    (depthPos : ∀ depth saved,
      gespeichertesRestbudget u.baum (s.lokal c).fortsetzungen = some (depth, saved) →
        0 < depth) :
    KostenRestAbnahme u.baum c s after := by
  have transfer : ∀ v, (Befehl.pruefeMass slot).uebertrag (s.lokal c) s.regionLive v =
      (s.lokal c).setzeMass slot := fun _ => rfl
  apply tick.restAbnahme_ausUebertrag transfer
  intro active rest budget
  apply rahmenRestbudget_lokalerSchritt active budget
  intro nextActive
  refine ⟨(Rahmen.setzeMass_aktivFelder nextActive).1, ?_⟩
  intro depth saved current stack here
  exact kostenRestMass_beiPositiverTiefe (u := u.baum) (r := s.lokal c)
    (next := (s.lokal c).setzeMass slot) tick.kopf nodup (depthPos depth saved stack) here
    (Rahmen.setzeMass_aktivFelder nextActive)

end Gabbro.Core.Beobachtung
