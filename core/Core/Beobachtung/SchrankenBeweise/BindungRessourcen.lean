module

public import Core.Beobachtung.SchrankenBeweise.Ressourcen.Startbuchung
public import Core.Beobachtung.SchrankenBeweise.RessourcenEinheit

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Ast.Semantik (Fragment Rahmen Zustand)

/-- Each published ideal start meets the declared bounds, for any catalogue grant. -/
theorem fragmentIdealSchranken (p : Fragment) (P : Plattform)
    (grenzen : Schrankendaten Nat Rahmen) : Annahme.SchrankenStart (p.einheit P grenzen) := by
  intro η lauf
  rw [lauf.2.2.2.1]
  refine ⟨fun _ _ _ => Nat.zero_le _, ?_⟩
  intro n grenze
  change grenzen.speicher = some n at grenze
  have test := I.Laeufe.start_erlaubt (p.einheit P grenzen) lauf
  change startRegionVoll grenzen.speicher η.start = false at test
  rw [fragment_start_bytes p P grenzen η.start]
  apply ENat.natCast_le_natCast.mpr
  apply Nat.le_of_not_gt
  intro voll
  simp only [startRegionVoll, grenze, Option.any, decide_eq_true voll, Bool.true_eq_false] at test

/-- A successful load starts with no continuations and with all granted bytes charged
    within the declared memory ceiling. -/
theorem fragmentLadeSchranken (p : Fragment) (P : Plattform)
    (grenzen : Schrankendaten Nat Rahmen) {a : AussenStart} {image : Ladung} {s : Zustand}
    (geladen : (p.einheit P grenzen).laden a image = some s) :
    StapelZustand (p.einheit P grenzen) s ∧ SpeicherZustand (p.einheit P grenzen) s := by
  obtain ⟨gleich, passt⟩ := p.laden_start P grenzen geladen
  subst s
  refine ⟨fun _ _ _ => Nat.zero_le _, ?_⟩
  intro n grenze
  rw [fragment_start_bytes p P grenzen a]
  exact ENat.natCast_le_natCast.mpr (passt n grenze)

/-- The loader premise discharges the resource start duty of every bound unit. -/
theorem bindungRessourcenStart (P : Plattform) (u : UnitMitSchranken) :
    ressourcenStartAussage (einheitMitSchranken P u) :=
  ressourcenStart_unterLade (fun _ _ _ geladen =>
    fragmentLadeSchranken (Ast.Semantik.fragment .unit u.baum) P
      (schrankenAusDeklaration u.deklaration) geladen)

end Gabbro.Core.Beobachtung
