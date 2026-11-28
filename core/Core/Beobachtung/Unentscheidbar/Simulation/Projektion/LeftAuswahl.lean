module

public import Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer.Sqrt

@[expose] public section

namespace Gabbro.Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-- Selection after the search: square the root, subtract from the input
    for the difference `d`, write `d` to the output speculatively, then
    overwrite it with the root unless `d` is smaller. Select offsets follow
    the search exit at 25. Only the scratch slots `frei + 0/1/2` are used. -/
def leftSel (ein aus frei : Nat) : List Befehl :=
  [.binden nameX (frei + 0), .lesen (frei + 1) 0, .blockEnde 1, .binden nameX (frei + 1), .lesen (frei + 2) 0, .blockEnde 1, .binaer .mul (frei + 1), .binden nameX (frei + 1), .lesen (frei + 2) 0, .blockEnde 1, .binden nameX ein, .lesen (frei + 1) 0, .blockEnde 1, .binaer .sub (frei + 1), .binden nameX (frei + 1), .lesen aus 0, .blockEnde 1, .binden nameX (frei + 0), .lesen (frei + 2) 0, .blockEnde 1, .vergleichen .lt (frei + 1), .springeWenn (frei + 1) true 4, .binden nameX (frei + 0), .lesen aus 0, .blockEnde 1]

/-- The relocatable block for `left`: search prefix followed by selection. -/
def leftBlk (ein aus frei : Nat) : List Befehl :=
  sqrtPrefix ein frei ++ leftSel ein aus frei

theorem leftBlkLaenge (ein aus frei : Nat) : (leftBlk ein aus frei).length = 50 := by
  rw [leftBlk, List.length_append, sqrtPrefixLaenge]
  rfl

theorem leftSelAt (ein aus frei offset : Nat) :
    (leftBlk ein aus frei)[25 + offset]? = (leftSel ein aus frei)[offset]? :=
  sqrtSelectionAt ein frei (leftSel ein aus frei) offset

/-- Selection states from the search exit, with `s` the integer root. -/
def frameL1 (e : Rahmen) (ein aus frei n : Nat) : Rahmen := { e with pc := 25 + 3, temp := Function.update e.temp (frei + 1) (some (natVal (Nat.sqrt n))) }
def frameL2 (e : Rahmen) (ein aus frei n : Nat) : Rahmen := { frameL1 e ein aus frei n with pc := 25 + 6, temp := Function.update (frameL1 e ein aus frei n).temp (frei + 2) (some (natVal (Nat.sqrt n))) }
def frameL3 (e : Rahmen) (ein aus frei n : Nat) : Rahmen := { frameL2 e ein aus frei n with pc := 25 + 7, temp := Function.update (frameL2 e ein aus frei n).temp (frei + 1) (some (Ganzzahl.pack ⟨_, _, Arith.auswerten .mul (Zahl.literal ((Nat.sqrt n : Nat) : Int)) (Zahl.literal ((Nat.sqrt n : Nat) : Int))⟩)) }
def frameL4 (e : Rahmen) (ein aus frei n : Nat) : Rahmen := { frameL3 e ein aus frei n with pc := 25 + 10, temp := Function.update (frameL3 e ein aus frei n).temp (frei + 2) (some (Ganzzahl.pack ⟨_, _, Arith.auswerten .mul (Zahl.literal ((Nat.sqrt n : Nat) : Int)) (Zahl.literal ((Nat.sqrt n : Nat) : Int))⟩)) }
def frameL5 (e : Rahmen) (ein aus frei n : Nat) : Rahmen := { frameL4 e ein aus frei n with pc := 25 + 13, temp := Function.update (frameL4 e ein aus frei n).temp (frei + 1) (some (natVal n)) }
def frameL6 (e : Rahmen) (ein aus frei n : Nat) : Rahmen := { frameL5 e ein aus frei n with pc := 25 + 14, temp := Function.update (frameL5 e ein aus frei n).temp (frei + 1) (some (Ganzzahl.pack ⟨_, _, Arith.auswerten .sub (Zahl.literal (n : Int)) (Arith.auswerten .mul (Zahl.literal ((Nat.sqrt n : Nat) : Int)) (Zahl.literal ((Nat.sqrt n : Nat) : Int)))⟩)) }
def frameL7 (e : Rahmen) (ein aus frei n : Nat) : Rahmen := { frameL6 e ein aus frei n with pc := 25 + 17, temp := Function.update (frameL6 e ein aus frei n).temp aus (some (Ganzzahl.pack ⟨_, _, Arith.auswerten .sub (Zahl.literal (n : Int)) (Arith.auswerten .mul (Zahl.literal ((Nat.sqrt n : Nat) : Int)) (Zahl.literal ((Nat.sqrt n : Nat) : Int)))⟩)) }
def frameL8 (e : Rahmen) (ein aus frei n : Nat) : Rahmen := { frameL7 e ein aus frei n with pc := 25 + 20, temp := Function.update (frameL7 e ein aus frei n).temp (frei + 2) (some (natVal (Nat.sqrt n))) }

/-- The difference `n - s * s` as a machine integer comparison. -/
def cmpBoolLeft (s n : Nat) : Bool := Compare.eval .lt ((n : Int) - (s : Int) * (s : Int)) (s : Int)
def frameL9 (e : Rahmen) (ein aus frei n : Nat) : Rahmen := { frameL8 e ein aus frei n with pc := 25 + 21, temp := Function.update (frameL8 e ein aus frei n).temp (frei + 1) (some ⟨.bool, cmpBoolLeft (Nat.sqrt n) n⟩) }

def frameL10t (e : Rahmen) (ein aus frei n : Nat) : Rahmen := { frameL9 e ein aus frei n with pc := 25 + 25 }
def frameL10e (e : Rahmen) (ein aus frei n : Nat) : Rahmen := { frameL9 e ein aus frei n with pc := 25 + 22 }
def frameL11e (e : Rahmen) (ein aus frei n : Nat) : Rahmen := { frameL10e e ein aus frei n with pc := 25 + 25, temp := Function.update (frameL10e e ein aus frei n).temp aus (some (natVal (Nat.sqrt n))) }

/-- The machine difference decides the same way as the natural one. -/
theorem decideDlt (s n : Nat) (h : s * s ≤ n) :
    decide (((n : Int) - (s : Int) * (s : Int)) < (s : Int)) =
      decide (n - s * s < s) := by
  simp only [intSubNat s n h, Nat.cast_lt]

/-- The unpairing splits on the difference against the root. -/
theorem hunLeft (n : Nat) : Nat.unpair n =
    (if n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n
      then (n - Nat.sqrt n * Nat.sqrt n, Nat.sqrt n)
      else (Nat.sqrt n, n - Nat.sqrt n * Nat.sqrt n - Nat.sqrt n)) := rfl

theorem selLink1 (ein aus frei n : Nat) (e : Rahmen)
    (hepc : e.pc = 25) (hes : e.temp (frei + 0) = some (natVal (Nat.sqrt n))) :
    (Schritt (leftBlk ein aus frei))^[3] (some e) =
      some (frameL1 e ein aus frei n) := by
  have g0 : (leftBlk ein aus frei)[25]? = some (.binden nameX (frei + 0)) :=
    (leftSelAt ein aus frei 0).trans (by rfl)
  have g1 : (leftBlk ein aus frei)[25 + 1]? = some (.lesen (frei + 1) 0) :=
    (leftSelAt ein aus frei 1).trans (by rfl)
  have g2 : (leftBlk ein aus frei)[25 + 2]? = some (.blockEnde 1) :=
    (leftSelAt ein aus frei 2).trans (by rfl)
  have e0 := laufKopie _ _ 25 (frei + 1) (frei + 0) _ hepc hes g0 g1 g2
  exact e0

theorem selLink2 (ein aus frei n : Nat) (e : Rahmen)
    (hepc : e.pc = 25) (hes : e.temp (frei + 0) = some (natVal (Nat.sqrt n))) :
    (Schritt (leftBlk ein aus frei))^[6] (some e) =
      some (frameL2 e ein aus frei n) := by
  have h11 := selLink1 ein aus frei n e hepc hes
  have hpc : (frameL1 e ein aus frei n).pc = 28 := rfl
  have hq : (frameL1 e ein aus frei n).temp (frei + 1) = some (natVal (Nat.sqrt n)) :=
    updateHit _ _ _
  have g0 : (leftBlk ein aus frei)[28]? = some (.binden nameX (frei + 1)) :=
    (leftSelAt ein aus frei 3).trans (by rfl)
  have g1 : (leftBlk ein aus frei)[28 + 1]? = some (.lesen (frei + 2) 0) :=
    (leftSelAt ein aus frei 4).trans (by rfl)
  have g2 : (leftBlk ein aus frei)[28 + 2]? = some (.blockEnde 1) :=
    (leftSelAt ein aus frei 5).trans (by rfl)
  have e0 := laufKopie _ _ 28 (frei + 2) (frei + 1) _ hpc hq g0 g1 g2
  exact laufFolge h11 e0

theorem selLink3 (ein aus frei n : Nat) (e : Rahmen)
    (hepc : e.pc = 25) (hes : e.temp (frei + 0) = some (natVal (Nat.sqrt n))) :
    (Schritt (leftBlk ein aus frei))^[7] (some e) =
      some (frameL3 e ein aus frei n) := by
  have h22 := selLink2 ein aus frei n e hepc hes
  have ha : (frameL2 e ein aus frei n).zahl (frei + 1) =
      some ⟨((Nat.sqrt n : Nat) : Int), ((Nat.sqrt n : Nat) : Int), Zahl.literal ((Nat.sqrt n : Nat) : Int)⟩ := by
    have hA : (frameL2 e ein aus frei n).temp (frei + 1) = some (natVal (Nat.sqrt n)) := by
      show Function.update _ (frei + 2) _ (frei + 1) = _
      rw [updateMiss _ _ _ _ (addNeLinks (by decide : (1 : Nat) ≠ 2))]
      exact updateHit _ _ _
    exact zahlOfNat _ _ _ hA
  have hb : (frameL2 e ein aus frei n).zahl (frei + 2) =
      some ⟨((Nat.sqrt n : Nat) : Int), ((Nat.sqrt n : Nat) : Int), Zahl.literal ((Nat.sqrt n : Nat) : Int)⟩ :=
    zahlOfNat _ _ _ (updateHit _ _ _)
  have g : (leftBlk ein aus frei)[31]? = some (.binaer .mul (frei + 1)) :=
    (leftSelAt ein aus frei 6).trans (by rfl)
  have step := schrittBinaer (leftBlk ein aus frei) (frameL2 e ein aus frei n) 31 (frei + 1) .mul _ _ (by rfl) ha hb g
  have e0 : (Schritt (leftBlk ein aus frei))^[1] (some (frameL2 e ein aus frei n)) =
      some (frameL3 e ein aus frei n) := by
    simpa only [Function.iterate_one] using! step
  exact laufFolge h22 e0

theorem selLink4 (ein aus frei n : Nat) (e : Rahmen)
    (hepc : e.pc = 25) (hes : e.temp (frei + 0) = some (natVal (Nat.sqrt n))) :
    (Schritt (leftBlk ein aus frei))^[10] (some e) =
      some (frameL4 e ein aus frei n) := by
  have h33 := selLink3 ein aus frei n e hepc hes
  have hq : (frameL3 e ein aus frei n).temp (frei + 1) = some (Ganzzahl.pack ⟨_, _, Arith.auswerten .mul (Zahl.literal ((Nat.sqrt n : Nat) : Int)) (Zahl.literal ((Nat.sqrt n : Nat) : Int))⟩) :=
    updateHit _ _ _
  have g0 : (leftBlk ein aus frei)[32]? = some (.binden nameX (frei + 1)) :=
    (leftSelAt ein aus frei 7).trans (by rfl)
  have g1 : (leftBlk ein aus frei)[32 + 1]? = some (.lesen (frei + 2) 0) :=
    (leftSelAt ein aus frei 8).trans (by rfl)
  have g2 : (leftBlk ein aus frei)[32 + 2]? = some (.blockEnde 1) :=
    (leftSelAt ein aus frei 9).trans (by rfl)
  have e0 := laufKopie _ _ 32 (frei + 2) (frei + 1) _ (by rfl : (frameL3 e ein aus frei n).pc = 32) hq g0 g1 g2
  exact laufFolge h33 e0

theorem selLink5 (ein aus frei n : Nat) (e : Rahmen)
    (hepc : e.pc = 25) (hes : e.temp (frei + 0) = some (natVal (Nat.sqrt n)))
    (heq : e.temp ein = some (natVal n)) (hein : ein < frei) :
    (Schritt (leftBlk ein aus frei))^[13] (some e) =
      some (frameL5 e ein aus frei n) := by
  have h44 := selLink4 ein aus frei n e hepc hes
  have hq : (frameL4 e ein aus frei n).temp ein = some (natVal n) := by
    show Function.update _ (frei + 2) _ ein = _
    rw [updateMiss _ _ _ _ (ltNeAdd hein)]
    show Function.update _ (frei + 1) _ ein = _
    rw [updateMiss _ _ _ _ (ltNeAdd hein)]
    show Function.update _ (frei + 2) _ ein = _
    rw [updateMiss _ _ _ _ (ltNeAdd hein)]
    show Function.update _ (frei + 1) _ ein = _
    rw [updateMiss _ _ _ _ (ltNeAdd hein)]
    exact heq
  have g0 : (leftBlk ein aus frei)[35]? = some (.binden nameX ein) :=
    (leftSelAt ein aus frei 10).trans (by rfl)
  have g1 : (leftBlk ein aus frei)[35 + 1]? = some (.lesen (frei + 1) 0) :=
    (leftSelAt ein aus frei 11).trans (by rfl)
  have g2 : (leftBlk ein aus frei)[35 + 2]? = some (.blockEnde 1) :=
    (leftSelAt ein aus frei 12).trans (by rfl)
  have e0 := laufKopie _ _ 35 (frei + 1) ein _ (by rfl) hq g0 g1 g2
  exact laufFolge h44 e0

theorem selLink6 (ein aus frei n : Nat) (e : Rahmen)
    (hepc : e.pc = 25) (hes : e.temp (frei + 0) = some (natVal (Nat.sqrt n)))
    (heq : e.temp ein = some (natVal n)) (hein : ein < frei) :
    (Schritt (leftBlk ein aus frei))^[14] (some e) =
      some (frameL6 e ein aus frei n) := by
  have h55 := selLink5 ein aus frei n e hepc hes heq hein
  have ha : (frameL5 e ein aus frei n).zahl (frei + 1) = some ⟨(n : Int), (n : Int), Zahl.literal (n : Int)⟩ := by
    have hA : (frameL5 e ein aus frei n).temp (frei + 1) = some (natVal n) := updateHit _ _ _
    exact zahlOfNat _ _ _ hA
  have hb : (frameL5 e ein aus frei n).zahl (frei + 2) = some ⟨_, _, Arith.auswerten .mul (Zahl.literal ((Nat.sqrt n : Nat) : Int)) (Zahl.literal ((Nat.sqrt n : Nat) : Int))⟩ := by
    have hA : (frameL5 e ein aus frei n).temp (frei + 2) = some (Ganzzahl.pack ⟨_, _, Arith.auswerten .mul (Zahl.literal ((Nat.sqrt n : Nat) : Int)) (Zahl.literal ((Nat.sqrt n : Nat) : Int))⟩) := by
      show Function.update _ (frei + 1) _ (frei + 2) = _
      rw [updateMiss _ _ _ _ (addNeLinks (by decide : (2 : Nat) ≠ 1))]
      exact updateHit _ _ _
    show (((frameL5 e ein aus frei n).temp (frei + 2)).bind alsGanzzahl) = some ⟨_, _, Arith.auswerten .mul (Zahl.literal ((Nat.sqrt n : Nat) : Int)) (Zahl.literal ((Nat.sqrt n : Nat) : Int))⟩
    rw [hA]
    rfl
  have g : (leftBlk ein aus frei)[38]? = some (.binaer .sub (frei + 1)) :=
    (leftSelAt ein aus frei 13).trans (by rfl)
  have step := schrittBinaer (leftBlk ein aus frei) (frameL5 e ein aus frei n) 38 (frei + 1) .sub _ _ (by rfl) ha hb g
  have e0 : (Schritt (leftBlk ein aus frei))^[1] (some (frameL5 e ein aus frei n)) =
      some (frameL6 e ein aus frei n) := by
    simpa only [Function.iterate_one] using! step
  exact laufFolge h55 e0

theorem selLink7 (ein aus frei n : Nat) (e : Rahmen)
    (hepc : e.pc = 25) (hes : e.temp (frei + 0) = some (natVal (Nat.sqrt n)))
    (heq : e.temp ein = some (natVal n)) (hein : ein < frei) :
    (Schritt (leftBlk ein aus frei))^[17] (some e) =
      some (frameL7 e ein aus frei n) := by
  have h66 := selLink6 ein aus frei n e hepc hes heq hein
  have hq : (frameL6 e ein aus frei n).temp (frei + 1) = some (Ganzzahl.pack ⟨_, _, Arith.auswerten .sub (Zahl.literal (n : Int)) (Arith.auswerten .mul (Zahl.literal ((Nat.sqrt n : Nat) : Int)) (Zahl.literal ((Nat.sqrt n : Nat) : Int)))⟩) :=
    updateHit _ _ _
  have g0 : (leftBlk ein aus frei)[39]? = some (.binden nameX (frei + 1)) :=
    (leftSelAt ein aus frei 14).trans (by rfl)
  have g1 : (leftBlk ein aus frei)[39 + 1]? = some (.lesen aus 0) :=
    (leftSelAt ein aus frei 15).trans (by rfl)
  have g2 : (leftBlk ein aus frei)[39 + 2]? = some (.blockEnde 1) :=
    (leftSelAt ein aus frei 16).trans (by rfl)
  have e0 := laufKopie _ _ 39 aus (frei + 1) _ (by rfl) hq g0 g1 g2
  exact laufFolge h66 e0

theorem selLink8 (ein aus frei n : Nat) (e : Rahmen)
    (hepc : e.pc = 25) (hes : e.temp (frei + 0) = some (natVal (Nat.sqrt n)))
    (heq : e.temp ein = some (natVal n)) (hein : ein < frei) (haus : aus < frei) :
    (Schritt (leftBlk ein aus frei))^[20] (some e) =
      some (frameL8 e ein aus frei n) := by
  have h77 := selLink7 ein aus frei n e hepc hes heq hein
  have hne0 : (frei + 0) ≠ aus := Ne.symm (Nat.ne_of_lt (by simpa only [Nat.add_zero] using haus))
  have hq : (frameL7 e ein aus frei n).temp (frei + 0) = some (natVal (Nat.sqrt n)) := by
    show Function.update _ aus _ (frei + 0) = _
    rw [updateMiss _ _ _ _ hne0]
    show Function.update _ (frei + 1) _ (frei + 0) = _
    rw [updateMiss _ _ _ _ (addNeLinks (by decide : (0 : Nat) ≠ 1))]
    show Function.update _ (frei + 1) _ (frei + 0) = _
    rw [updateMiss _ _ _ _ (addNeLinks (by decide : (0 : Nat) ≠ 1))]
    show Function.update _ (frei + 2) _ (frei + 0) = _
    rw [updateMiss _ _ _ _ (addNeLinks (by decide : (0 : Nat) ≠ 2))]
    show Function.update _ (frei + 1) _ (frei + 0) = _
    rw [updateMiss _ _ _ _ (addNeLinks (by decide : (0 : Nat) ≠ 1))]
    show Function.update _ (frei + 2) _ (frei + 0) = _
    rw [updateMiss _ _ _ _ (addNeLinks (by decide : (0 : Nat) ≠ 2))]
    show Function.update _ (frei + 1) _ (frei + 0) = _
    rw [updateMiss _ _ _ _ (addNeLinks (by decide : (0 : Nat) ≠ 1))]
    exact hes
  have g0 : (leftBlk ein aus frei)[42]? = some (.binden nameX (frei + 0)) :=
    (leftSelAt ein aus frei 17).trans (by rfl)
  have g1 : (leftBlk ein aus frei)[42 + 1]? = some (.lesen (frei + 2) 0) :=
    (leftSelAt ein aus frei 18).trans (by rfl)
  have g2 : (leftBlk ein aus frei)[42 + 2]? = some (.blockEnde 1) :=
    (leftSelAt ein aus frei 19).trans (by rfl)
  have e0 := laufKopie _ _ 42 (frei + 2) (frei + 0) _ (by rfl) hq g0 g1 g2
  exact laufFolge h77 e0

theorem selLink9 (ein aus frei n : Nat) (e : Rahmen)
    (hepc : e.pc = 25) (hes : e.temp (frei + 0) = some (natVal (Nat.sqrt n)))
    (heq : e.temp ein = some (natVal n)) (hein : ein < frei) (haus : aus < frei) :
    (Schritt (leftBlk ein aus frei))^[21] (some e) =
      some (frameL9 e ein aus frei n) := by
  have h88 := selLink8 ein aus frei n e hepc hes heq hein haus
  have ha : (frameL8 e ein aus frei n).zahl (frei + 1) = some ⟨_, _, Arith.auswerten .sub (Zahl.literal (n : Int)) (Arith.auswerten .mul (Zahl.literal ((Nat.sqrt n : Nat) : Int)) (Zahl.literal ((Nat.sqrt n : Nat) : Int)))⟩ := by
    have hA : (frameL8 e ein aus frei n).temp (frei + 1) = some (Ganzzahl.pack ⟨_, _, Arith.auswerten .sub (Zahl.literal (n : Int)) (Arith.auswerten .mul (Zahl.literal ((Nat.sqrt n : Nat) : Int)) (Zahl.literal ((Nat.sqrt n : Nat) : Int)))⟩) := by
      show Function.update _ (frei + 2) _ (frei + 1) = _
      rw [updateMiss _ _ _ _ (addNeLinks (by decide : (1 : Nat) ≠ 2))]
      show Function.update _ aus _ (frei + 1) = _
      rw [updateMiss _ _ _ _ (scratchNeAus (Nat.le_add_right frei 1) haus)]
      exact updateHit _ _ _
    show (((frameL8 e ein aus frei n).temp (frei + 1)).bind alsGanzzahl) = some ⟨_, _, Arith.auswerten .sub (Zahl.literal (n : Int)) (Arith.auswerten .mul (Zahl.literal ((Nat.sqrt n : Nat) : Int)) (Zahl.literal ((Nat.sqrt n : Nat) : Int)))⟩
    rw [hA]
    rfl
  have hb : (frameL8 e ein aus frei n).zahl (frei + 2) = some ⟨((Nat.sqrt n : Nat) : Int), ((Nat.sqrt n : Nat) : Int), Zahl.literal ((Nat.sqrt n : Nat) : Int)⟩ :=
    zahlOfNat _ _ _ (updateHit _ _ _)
  have g : (leftBlk ein aus frei)[45]? = some (.vergleichen .lt (frei + 1)) :=
    (leftSelAt ein aus frei 20).trans (by rfl)
  have step := schrittVergleichen (leftBlk ein aus frei) (frameL8 e ein aus frei n) 45 (frei + 1) .lt _ _ (by rfl) ha hb g
  have e0 : (Schritt (leftBlk ein aus frei))^[1] (some (frameL8 e ein aus frei n)) =
      some (frameL9 e ein aus frei n) := by
    simpa only [Function.iterate_one] using! step
  exact laufFolge h88 e0

end Gabbro.Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer
