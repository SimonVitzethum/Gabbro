module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.SequentialBasics
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Linear.RestlinearRahmen
public import Core.Beobachtung.SchrankenBeweise.Kosten.FensterSchritt

public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem zuweisungRahmen {b : Befehl} {r : Rahmen} {live : Nat → Bool} {v : Int}
    (art : kostenTaktart b = .zuweisung) :
    (b.uebertrag r live v).pc = r.pc + 1 ∧
    (b.uebertrag r live v).fortsetzungen = r.fortsetzungen ∧
    (b.uebertrag r live v).funktion = r.funktion ∧
    (b.uebertrag r live v).zaehler = r.zaehler := by
  cases b <;> simp only [kostenTaktart] at art
  all_goals try cases art
  all_goals exact ⟨rfl, rfl, rfl, rfl⟩

private theorem zugriffRahmen (z : Zugriffsform) (finite : endlicherBefehl (.zugriff z) = true)
    (r : Rahmen) (v : Int) :
    ¬ (z.uebertrag r v).Aktiv ∨
    ((z.uebertrag r v).pc = r.pc + 1 ∧
      (z.uebertrag r v).fortsetzungen = r.fortsetzungen ∧
      (z.uebertrag r v).funktion = r.funktion ∧
      (z.uebertrag r v).zaehler = r.zaehler) := by
  have boundRead (dst : Nat) (type : Ty .value) :
      ¬ (r.bindeGelesen dst type v).Aktiv ∨
      ((r.bindeGelesen dst type v).pc = r.pc + 1 ∧
        (r.bindeGelesen dst type v).fortsetzungen = r.fortsetzungen ∧
        (r.bindeGelesen dst type v).funktion = r.funktion ∧
        (r.bindeGelesen dst type v).zaehler = r.zaehler) := by
    unfold Rahmen.bindeGelesen
    split
    · exact .inr ⟨rfl, rfl, rfl, rfl⟩
    · exact .inl fun active => by cases active.1
  cases z <;> first
    | exact .inr ⟨rfl, rfl, rfl, rfl⟩
    | exact boundRead _ _
    | cases finite

/-- A loaded sequential tick either ends its frame or advances to the next
    instruction with the same budget owner, counters and saved stack. The
    estimator rules out an access that may retry at the same address. -/
theorem KostenEigentakt.sequenziellerRahmen
    {P : Plattform} {u : UnitMitSchranken} {ρ : Lauf (einheitMitSchranken P u)}
    {t : Nat} {c : Kontext} {s after : Zustand} {b : Befehl}
    {tab : KostenTabelle} {z : Wirkungsklasse → KlassenKostenzeile} {E : Nat}
    (tick : KostenEigentakt ρ t c s after b) (seq : sequentialArt b)
    (estimate : schaetzeEinheit z tab u.baum = some E) :
    (s.lokal c).Aktiv ∧
      (¬ (after.lokal c).Aktiv ∨
        ((after.lokal c).Aktiv ∧ (after.lokal c).pc = (s.lokal c).pc + 1 ∧
          (after.lokal c).fortsetzungen = (s.lokal c).fortsetzungen ∧
          (after.lokal c).funktion = (s.lokal c).funktion ∧
          (after.lokal c).zaehler = (s.lokal c).zaehler)) := by
  obtain ⟨_, seen⟩ := tick.spur
  obtain ⟨executed, found, active, moved | refused⟩ :=
    kostenRahmen_imTakt tick.erster tick.letzter seen
  · have same := Option.some.inj (found.symm.trans tick.kopf)
    subst executed
    obtain ⟨value, frames⟩ := moved
    refine ⟨active, ?_⟩
    rw [frames, Function.update_self]
    let r := s.lokal c
    let out := b.uebertrag r s.regionLive value
    have shape (running : out.Aktiv) :
        out.pc = r.pc + 1 ∧ out.fortsetzungen = r.fortsetzungen ∧
          out.funktion = r.funktion ∧ out.zaehler = r.zaehler := by
      rcases seq with assigns | linear | access
      · exact zuweisungRahmen assigns
      · exact (kostenLinearRahmen linear).resolve_left (fun closed => closed running)
      · have isAccess : ∃ form, b = .zugriff form := by
          cases b <;> simp only [kostenTaktart] at access
          all_goals first | exact ⟨_, rfl⟩ | cases access
        obtain ⟨form, rfl⟩ := isAccess
        have allowed := (schaetzeEinheit_gepruefteBefehle estimate (List.mem_of_getElem? tick.kopf)).1
        exact (zugriffRahmen form allowed r value).resolve_left (fun closed => closed running)
    have transfer : ¬ out.Aktiv ∨ (out.Aktiv ∧ out.pc = r.pc + 1 ∧
        out.fortsetzungen = r.fortsetzungen ∧ out.funktion = r.funktion ∧
        out.zaehler = r.zaehler) := by
      by_cases running : out.Aktiv
      · exact .inr ⟨running, shape running⟩
      · exact .inl running
    cases cap : (schrankenAusDeklaration u.deklaration).stapel with
    | none =>
      simpa only [Schrittform.mitStapelgrenze, cap, Befehl.form, out, r] using transfer
    | some limit =>
      simp only [Schrittform.mitStapelgrenze, cap, Befehl.form, Rahmen.begrenzeStapel]
      by_cases h : (b.uebertrag (s.lokal c) s.regionLive value).fortsetzungen.length ≤ limit
      · simpa only [h, if_true] using transfer
      · simp only [h, if_false]
        exact .inl fun running => by cases running.1
  · refine ⟨active, ?_⟩
    rw [refused, Function.update_self]
    exact .inl fun running => by cases running.1

end Gabbro.Core.Beobachtung
