module

public import Core.Beobachtung.SchrankenBeweise.Ressourcen.Maschinengrenzen
public import Core.Beobachtung.Fluss.Lader
public import Core.Verfeinerung.Formen.Abdeckung

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Annahme Katalog Maschine
open Ast.Semantik (Fragment Rahmen)

/-- Bound elaboration establishes the two start obligations, matches every concrete start
    through refinement, and makes a refusal public in both low traces. -/
def GebundenerStartAussage : Prop :=
  ∀ P u, let E := einheitMitSchranken P u
    SchrankenStart E ∧ ressourcenStartAussage E ∧
      (∀ h (ρ : Lauf E), Laeufe E h ρ → ∃ η : I.Gesamtlauf E,
        I.GesamtLaeufe E η ∧ I.GesamtSim E ρ η) ∧
      StartRegionNIAussage E

theorem gebundenerStart : GebundenerStartAussage := by
  intro P u
  let p := Ast.Semantik.fragment .unit u.baum
  let grenzen := schrankenAusDeklaration u.deklaration
  exact ⟨fragmentIdealSchranken p P grenzen, ressourcenschutz_start P p grenzen,
    fun _ _ lauf => I.sim_gesamt_im_lauf ((p.simBasis P grenzen).mit_formen
      (Ast.Semantik.sim_formen p P grenzen)) lauf,
    fragment_regionVoll_ni p P grenzen⟩

/-- Adding only a memory ceiling to an accepted source fragment takes a subset of
    its ideal executions and discharges the finite resource rules on that subset. -/
theorem fragment_akzeptiert_speicher (p : Fragment) (P : Plattform) (n : Nat)
    (offen : Akzeptiert (p.einheit P)) :
    Akzeptiert (p.einheit P { speicher := some n }) := by
  let grenzen : Schrankendaten Nat Rahmen := { speicher := some n }
  let E := p.einheit P grenzen
  let O := p.einheit P
  let offenLauf (η : I.Lauf E) : I.Lauf O := ⟨η.start, η.umgebung, η.hw, η.zeit, η.belegt⟩
  have offenLaeufe (η : I.Lauf E) (lauf : I.Laeufe E η) : I.Laeufe O (offenLauf η) :=
    ⟨lauf.1, lauf.2.1, lauf.2.2.1, lauf.2.2.2.1, lauf.2.2.2.2.1, lauf.2.2.2.2.2.1, rfl⟩
  obtain ⟨⟨katalog, regeln, ⟨zulassung, schritt, antwort⟩, fluss, _, abschnitt, domaenen⟩,
    klauseln, waechter, warten, halter⟩ := offen
  refine ⟨⟨katalog, regeln, ⟨zulassung, schritt, ?_⟩, fluss, ressourcenschutz_schrankenLokal P p grenzen,
    abschnitt, domaenen⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro η lauf
    exact antwort (offenLauf η) (offenLaeufe η lauf)
  · intro η lauf
    exact klauseln (offenLauf η) (offenLaeufe η lauf)
  · intro η lauf
    exact waechter (offenLauf η) (offenLaeufe η lauf)
  · intro η lauf
    exact warten (offenLauf η) (offenLaeufe η lauf)
  · intro η lauf
    exact halter (offenLauf η) (offenLaeufe η lauf)

end Gabbro.Core.Beobachtung
