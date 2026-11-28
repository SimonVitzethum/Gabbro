module

public import Core.Beobachtung.SchrankenBeweise.Ressourcen.Startbuchung
public import Core.Beobachtung.SchrankenBeweise.RessourcenEinheit

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Ast.Semantik (Fragment Rahmen Zustand)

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
