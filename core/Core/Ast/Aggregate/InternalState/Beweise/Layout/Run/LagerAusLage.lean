/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Run/LagerAusLage.lean
  Subject:   The loader-position premise of the install bound follows from the
             run-level loader-location invariant. It gives the implication from
             an unactivated frame to a loader counter; the converse direction
             (an unactivated frame at a definition header) needs the body
             invariant's header consequence and is reported separately.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderLageLauf

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

/-- At every reached frame, an unactivated function pointer lies in the loader
    band. This is the loader-position part of the install premise. -/
theorem lager_aus_laderLage {P : Plattform} {u : UnitMitSchranken} {h : Katalog.Umgebung}
    {ρ : Lauf (einheitMitSchranken P u)} (run : Laeufe (einheitMitSchranken P u) h ρ)
    (t : Nat) {s : Zustand} (cut : ρ.zeit.zustand t = some s) :
    ∀ c, (s.lokal c).funktion = none → LaderPcUnit u.baum (s.lokal c).pc := by
  intro c
  exact (laderLage_lauf (P := P) (u := u) (h := h) (ρ := ρ) run t cut c).1

end Gabbro.Core.Ast.InternalState
