module

public import Core.Linken.Chirurgie.EintrittBand

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- At a linked start state only the entry context runs, and it starts at position zero. A running
    context whose position lies in a module band therefore starts that module at offset zero: this
    is entry form (iii). -/
theorem eintrittszustand_bei_startzustand (plan : Bauplan) (a : AussenStart)
    (m : Modul) (off : Nat) (c : Kontext) :
    let s := (I.startzustand ((verknuepfteFragmente plan).einheit plan.plattform) a).2
    s.status c = .laeuft →
    (s.lokal c).pc = off →
    off + m.fragment.code.length > 0 →
    Eintrittszustand m (zustandImModul off c s) := by
  dsimp only
  intro hstatus hpc hlen
  have hc : c = eintritt := by
    by_cases h : c = eintritt
    · exact h
    · exfalso
      have h' := hstatus
      simp only [I.startzustand, Zustand.start, Fragment.einheit, startdaten, h, if_false] at h'
      cases h'
  subst c
  have hpc0 : (((I.startzustand ((verknuepfteFragmente plan).einheit plan.plattform) a).2).lokal
      eintritt).pc = 0 := by
    simp only [I.startzustand, Zustand.start, Fragment.einheit, startdaten, if_true]
  have hoff : off = 0 := by omega
  subst off
  apply eintrittszustand_bei_null m 0 eintritt
  · simpa only [hpc0] using hpc
  · exact hstatus
  · simp only [zustandImModul, frameZurueck, I.startzustand, Zustand.start, Fragment.einheit,
      startdaten, Rahmen.start, if_true]
  · simp only [zustandImModul, frameZurueck, I.startzustand, Zustand.start, Fragment.einheit,
      startdaten, Rahmen.start, if_true]

/-- After a linked restart only the recovery context runs, at position zero. As at the initial
    start, a band containing that position is entered at offset zero (form iii). -/
theorem eintrittszustand_nach_absturz_band (plan : Bauplan) (frag : Fragment)
    (ρ : I.Lauf (frag.einheit plan.plattform)) (j : Nat) (s' : Zustand)
    (step : AbsturzSchritt (frag.einheit plan.plattform).einrichtung.persistenzRegion
      (frag.einheit plan.plattform).einrichtung.wiederanlauf
      (frag.einheit plan.plattform).katalog ρ.hw j (ρ.zeit.zustand j) absturzSpur s')
    (hlink : linke plan = some frag) (m : Modul) (off : Nat) (c : Kontext)
    (hstatus : s'.status c = .laeuft)
    (hpcin : off ≤ (s'.lokal c).pc ∧ (s'.lokal c).pc < off + m.fragment.code.length) :
    Eintrittszustand m (zustandImModul off c s') := by
  obtain ⟨_hok, hfrag⟩ := linke_eq_some hlink
  subst hfrag
  let sN := (ρ.zeit.zustand j).wiederanlauf
    ((verknuepfteFragmente plan).einheit plan.plattform).einrichtung.wiederanlauf j
    (nachAbsturz (ρ.zeit.zustand j).persistenz)
  have hs' : s' = sN := step.genau.2
  rw [hs'] at hstatus hpcin ⊢
  have hc : c = eintritt := by
    by_cases h : c = eintritt
    · exact h
    · exfalso
      have h' := hstatus
      simp only [sN, Zustand.wiederanlauf, Fragment.einheit, einrichtung, Zustand.start, startdaten,
        h, if_false] at h'
      cases h'
  subst c
  have hpc0 : (sN.lokal eintritt).pc = 0 := by
    simp only [sN, Zustand.wiederanlauf, Fragment.einheit, einrichtung, Zustand.start, startdaten,
      Rahmen.start, if_true]
  have hoff : off = 0 := by omega
  subst off
  apply eintrittszustand_bei_null m 0 eintritt
  · simpa only [hpc0] using hpcin.1
  · exact hstatus
  · simp only [zustandImModul, frameZurueck, sN, Zustand.wiederanlauf, Fragment.einheit, einrichtung,
      Zustand.start, startdaten, Rahmen.start]
  · simp only [zustandImModul, frameZurueck, sN, Zustand.wiederanlauf, Fragment.einheit, einrichtung,
      Zustand.start, startdaten, Rahmen.start]

end Gabbro.Core.Linken
