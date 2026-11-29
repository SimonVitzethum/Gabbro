module

public import Core.Linken.Chirurgie.Montage.SegmentStart

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- At cut zero of a valid run, only the entry context runs and it starts at position zero. An
    in-band start is therefore entry form (iii). -/
theorem eintrittszustand_bei_laufstart (plan : Bauplan) (m : Modul) (off : Nat) (c : Kontext)
    (ρ : I.Lauf ((verknuepfteFragmente plan).einheit plan.plattform)) (hρ : I.Laeufe _ ρ)
    (hpc : off ≤ ((ρ.zeit.zustand 0).lokal c).pc ∧
      ((ρ.zeit.zustand 0).lokal c).pc < off + m.fragment.code.length)
    (hstatus : (ρ.zeit.zustand 0).status c = .laeuft) :
    Eintrittszustand m (zustandImModul off c (ρ.zeit.zustand 0)) := by
  rw [hρ.2.2.2.1] at hpc hstatus ⊢
  have hc : c = eintritt := by
    by_cases hce : c = eintritt
    · exact hce
    · exfalso
      have hs := hstatus
      simp only [I.startzustand, Zustand.start, Fragment.einheit, startdaten, hce, if_false] at hs
      cases hs
  subst c
  have hpc0 : (((I.startzustand ((verknuepfteFragmente plan).einheit plan.plattform)
      ρ.start).2).lokal eintritt).pc = 0 := by
    simp only [I.startzustand, Zustand.start, Fragment.einheit, startdaten, if_true]
  have hoff : off = 0 := by omega
  subst off
  apply eintrittszustand_bei_null m 0 eintritt
  · exact hpc0
  · exact hstatus
  · simp only [zustandImModul, frameZurueck, I.startzustand, Zustand.start, Fragment.einheit,
      startdaten, Rahmen.start, if_true]
  · simp only [zustandImModul, frameZurueck, I.startzustand, Zustand.start, Fragment.einheit,
      startdaten, Rahmen.start, if_true]

end Gabbro.Core.Linken
