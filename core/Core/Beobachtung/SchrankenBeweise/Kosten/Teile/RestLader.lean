module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The estimator's derived table is the full table of the deepest layer. -/
private theorem berechneKostenTabelle_gleich_kostenEbene {u : Ast.Unit} {derived : KostenTabelle}
    (computed : berechneKostenTabelle u = some derived) :
    kostenEbene u (kostenTiefe u) = some derived := by
  unfold berechneKostenTabelle at computed
  dsimp only at computed
  split at computed
  · rename_i hasLoop
    cases computed
  · rename_i clean
    split at computed
    · rename_i nodup
      have layers := schaetzeEbenen_eq_volleAufrufEbenen (funktionsKerne u.2) (kostenTiefe u)
        ((funktionsKerne u.2).map fun (name, kern) => (name, kern.prologKosten)) (by
        induction funktionsKerne u.2 with
        | nil => rfl
        | cons row rest ih => simp only [List.map_cons, ih, Prod.fst])
      unfold kostenEbene
      dsimp only
      simp only [clean, Bool.false_eq_true, if_false]
      rw [← layers]
      exact computed
    · cases computed

/-- A defined estimate supplies the deepest table and bounds its loader entry. -/
theorem kostenEbene_ausEstimate {z : Wirkungsklasse → KlassenKostenzeile} {tab : KostenTabelle}
    {u : Ast.Unit} {E : Nat} (estimated : schaetzeEinheit z tab u = some E) :
    ∃ derived entry, kostenEbene u (kostenTiefe u) = some derived ∧
      schaetzeEintritt derived u = some entry ∧ entry ≤ E := by
  obtain ⟨derived, entry, computed, start, bound, _⟩ := schaetzeEinheit_teilgrenzen estimated
  exact ⟨derived, entry, berechneKostenTabelle_gleich_kostenEbene computed, start, bound⟩

/-- At a loader-start cut the entry context owns a fresh frame: no saved
    continuations, no function, no installed counters and no terminal outcome. -/
theorem startRahmenFelder {P : Plattform} {u : UnitMitSchranken} {h : Umgebung}
    {ρ : Lauf (einheitMitSchranken P u)} {a b : Nat} {s : Zustand}
    (segment : EintrittSegmentAussage P u ρ a b) (loader : a = 0)
    (run : Laeufe (einheitMitSchranken P u) h ρ) (cut : ρ.zeit.zustand a = some s) :
    (s.lokal eintritt).pc = 0 ∧ (s.lokal eintritt).fortsetzungen = [] ∧
      (s.lokal eintritt).funktion = none ∧ (s.lokal eintritt).zaehler = (fun _ => none) ∧
      (s.lokal eintritt).stopp = none ∧ (s.lokal eintritt).rueckgabe = none := by
  subst a
  obtain ⟨platform, regions, kanaele, frame⟩ := segment.startRahmen run cut
  rw [frame]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Gabbro.Core.Beobachtung
