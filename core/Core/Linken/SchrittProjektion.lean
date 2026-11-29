module

public import Core.Linken.OffenSchluss
public import Core.Linken.LaufChirurgie
public import Core.Linken.RelativBefehl

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- A private instruction's evaluation commutes with relocation. This is the restriction of
    `auswerten_projektion` to the frame-only classes, where no read value or region answer is
    consulted. -/
theorem auswerten_projektion_privat (off : Nat) (b : Befehl) (r : Rahmen) (live : Nat → Bool)
    (hpriv : b.Privat) (hpc : off ≤ r.pc) :
    b.auswerten (frameZurueck off r) live = frameZurueck off (b.auswerten r live) := by
  exact auswerten_projektion off b r live hpc 0

/-- Relocation commutes with the whole frame step of a private instruction. -/
theorem zustandImModul_nach_privat (off : Nat) (c : Kontext) (b : Befehl) (hpriv : b.Privat)
    (s : Zustand) (hpc : off ≤ (s.lokal c).pc) :
    zustandImModul off c (b.nach c s) = b.nach c (zustandImModul off c s) := by
  unfold Befehl.nach
  rw [show (zustandImModul off c s).regionLive = s.regionLive from rfl]
  unfold zustandImModul
  simp only [Function.update_self, Function.update_idem]
  rw [← auswerten_projektion_privat off b (s.lokal c) s.regionLive hpriv hpc]

/-- Relocation commutes with the machine transfer of a private instruction. A private plan does not
    read the frame, and `maschinennach` never touches the local map. -/
theorem zustandImModul_maschinennach (off : Nat) (c : Kontext) (b : Befehl) (hpriv : b.Privat)
    (t : Nat) (s u : Zustand) :
    zustandImModul off c (b.maschinennach t c s u) =
      b.maschinennach t c (zustandImModul off c s) (zustandImModul off c u) := by
  unfold Befehl.maschinennach
  have hp : (b.plan (s.lokal c) 0).aktion = (b.plan ((zustandImModul off c s).lokal c) 0).aktion := by
    rw [Befehl.plan_privat_unabhaengig b hpriv (s.lokal c) ((zustandImModul off c s).lokal c) 0]
  rw [hp]
  unfold zustandImModul
  cases h : (b.plan (frameZurueck off (s.lokal c)) 0).aktion <;>
    simp only [h, Function.update_self, Function.update_idem]

end Gabbro.Core.Linken
