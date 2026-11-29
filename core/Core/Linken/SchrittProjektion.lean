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

/-- A private context step of the whole at a position inside module `m` projects to a context step
    of `m` at the relocated state. The rule and the execution of a private instruction depend only
    on the instruction and the acting frame, and the relocated frame carries the same temporaries. -/
theorem I.Schritt.kontext_projiziert (plan : Bauplan) (m : Modul) (off : Nat) (hw : HwLauf)
    (t : Nat) (c : Kontext) (s : Zustand) (b : Befehl) (hprivb : b.Privat)
    (hpc : off ≤ (s.lokal c).pc)
    (head_m : kopf m.fragment.code (zustandImModul off c s) c = some b)
    (keinAbsturz : (hw.angebot t).crash = false)
    (bereit : KannSchreiten hw t c (zustandImModul off c s)) :
    let Em := m.fragment.einheit plan.plattform
    I.Schritt Em.einrichtung Em.system Em.katalog hw t (zustandImModul off c s)
      (.kontext c (), ⟨[], []⟩) (zustandImModul off c (b.maschinennach t c s (b.nach c s))) := by
  dsimp only
  rw [zustandImModul_maschinennach off c b hprivb t s (b.nach c s)]
  rw [zustandImModul_nach_privat off c b hprivb s hpc]
  refine .kontext (u := b.nach c (zustandImModul off c s))
    (plan := b.plan ((zustandImModul off c s).lokal c) 0)
    keinAbsturz bereit ?_ ?_
  · refine ⟨b, head_m, ?_⟩
    exact (b.ideal_privat hprivb c (zustandImModul off c s) ()
      [b.plan ((zustandImModul off c s).lokal c) 0]
      (b.nach c (zustandImModul off c s))).2 ⟨rfl, rfl⟩
  · exact Befehl.vollzug (m.fragment.einheit plan.plattform).einrichtung b t c
      (zustandImModul off c s) hprivb

end Gabbro.Core.Linken
