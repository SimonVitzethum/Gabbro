module

public import Core.Beobachtung.SchrankenBeweise.Ressourcen.Maschinengrenzen
public import Core.Beobachtung.Fluss.Lader
public import Core.Verfeinerung.Formen.Abdeckung

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Annahme Katalog Maschine
open Ast.Semantik (Fragment Rahmen)

/-- An oversized catalogue-conformant grant is rejected by both starts before either
    publishes an initial state. It supplies no implementation or ideal execution. -/
def StartAblehnungAussage (p : Fragment) (P : Plattform) (grenzen : Schrankendaten Nat Rahmen) : Prop :=
  let E := p.einheit P grenzen
  ∀ {h s}, Hardware E.katalog h → E.ZulStart h s →
    startRegionVoll grenzen.speicher s = true →
    Ast.Semantik.ladeStartbuchung p.eingang p.eintritte p.speicher P s (h.lade E.bild)
        grenzen.speicher = .error .regionVoll ∧
    (I.start E s).2 = .error .regionVoll ∧ E.laden s (h.lade E.bild) = none ∧
    (¬ ∃ ρ, Laeufe E h ρ ∧ ρ.start = s) ∧
    (¬ ∃ η, I.Laeufe E η ∧ η.start = s)

theorem startAblehnung (p : Fragment) (P : Plattform) (grenzen : Schrankendaten Nat Rahmen) :
    StartAblehnungAussage p P grenzen := by
  intro h s hardware zul voll
  let E := p.einheit P grenzen
  have ideal := I.start_regionVoll E voll
  refine ⟨?_, ideal, ?_, kein_lauf_bei_regionVoll E voll, ?_⟩
  · have gueltig : Ast.Semantik.bild.gueltig h.ziel := hardware.ziel.symm ▸ zul.1
    have zeile := hardware.lader Ast.Semantik.bild gueltig
    have start : (h.lade Ast.Semantik.bild).starts 0 = some 0 := lader_start zeile 0
    have byte : (h.lade Ast.Semantik.bild).bytes 0 = some 0 := (zeile.2.1 0 0 rfl).2
    unfold Ast.Semantik.ladeStartbuchung
    rw [if_pos ⟨start, byte⟩]
    simp only [startRegionVoll, Option.any, decide_eq_true voll, ite_true]
  · rw [p.laden_ideal P grenzen hardware zul, ideal]
    rfl
  · rintro ⟨η, lauf, startEq⟩
    exact Bool.noConfusion (voll.symm.trans (startEq ▸ I.Laeufe.start_erlaubt E lauf))

/-- Bound elaboration establishes the start obligations, refines every admitted
    execution and exposes the public result of a refused grant. -/
def GebundenerStartAussage : Prop :=
  ∀ P u, let E := einheitMitSchranken P u
    SchrankenStart E ∧ ressourcenStartAussage E ∧
      (∀ h (ρ : Lauf E), Laeufe E h ρ → ∃ η : I.Gesamtlauf E,
        I.GesamtLaeufe E η ∧ I.GesamtSim E ρ η) ∧
      StartAblehnungAussage (Ast.Semantik.fragment .unit u.baum) P
        (schrankenAusDeklaration u.deklaration) ∧ StartRegionNIAussage E

theorem gebundenerStart : GebundenerStartAussage := by
  intro P u
  let p := Ast.Semantik.fragment .unit u.baum
  let grenzen := schrankenAusDeklaration u.deklaration
  exact ⟨fragmentIdealSchranken p P grenzen, ressourcenschutz_start P p grenzen,
    fun _ _ lauf => I.sim_gesamt_im_lauf ((p.simBasis P grenzen).mit_formen
      (Ast.Semantik.sim_formen p P grenzen)) lauf,
    startAblehnung p P grenzen, fragment_regionVoll_ni p P grenzen⟩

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
  obtain ⟨⟨katalog, regeln, ⟨zulassung, schritt, antwort⟩, fluss, _, abschnitt, domaenen, namen⟩,
    klauseln, waechter, warten, halter⟩ := offen
  refine ⟨⟨katalog, regeln, ⟨zulassung, schritt, ?_⟩, fluss, ressourcenschutz_schrankenLokal P p grenzen,
    abschnitt, domaenen, namen⟩, ?_, ⟨?_, ?_, ?_⟩⟩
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
