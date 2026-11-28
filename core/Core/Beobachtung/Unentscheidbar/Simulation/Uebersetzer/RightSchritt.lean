module

public import Core.Beobachtung.Unentscheidbar.Simulation.Projektion.RightPraefix

@[expose] public section

namespace Gabbro.Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

theorem selLinkR8 (ein aus frei n : Nat) (e : Rahmen)
    (hepc : e.pc = 25) (hes : e.temp (frei + 0) = some (natVal (Nat.sqrt n)))
    (heq : e.temp ein = some (natVal n)) (hein : ein < frei) :
    (Schritt (rightBlk ein aus frei))^[20] (some e) = some (frameR8 e ein aus frei n) := by
  have h77 := selLinkR7 ein aus frei n e hepc hes heq hein
  have hq : (frameR7 e ein aus frei n).temp (frei + 0) = some (natVal (Nat.sqrt n)) := by
    show Function.update _ (frei + 3) _ (frei + 0) = _
    rw [updateMiss _ _ _ _ (addNeLinks (by decide : (0 : Nat) ≠ 3))]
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
  have g0 : (rightBlk ein aus frei)[42]? = some (.binden nameX (frei + 0)) :=
    (rightSelAt ein aus frei 17).trans (by rfl)
  have g1 : (rightBlk ein aus frei)[42 + 1]? = some (.lesen (frei + 2) 0) :=
    (rightSelAt ein aus frei 18).trans (by rfl)
  have g2 : (rightBlk ein aus frei)[42 + 2]? = some (.blockEnde 1) :=
    (rightSelAt ein aus frei 19).trans (by rfl)
  have e0 := laufKopie _ _ 42 (frei + 2) (frei + 0) _ (by rfl) hq g0 g1 g2
  exact laufFolge h77 e0

theorem selLinkR9 (ein aus frei n : Nat) (e : Rahmen)
    (hepc : e.pc = 25) (hes : e.temp (frei + 0) = some (natVal (Nat.sqrt n)))
    (heq : e.temp ein = some (natVal n)) (hein : ein < frei) :
    (Schritt (rightBlk ein aus frei))^[21] (some e) = some (frameR9 e ein aus frei n) := by
  have h88 := selLinkR8 ein aus frei n e hepc hes heq hein
  have ha : (frameR8 e ein aus frei n).zahl (frei + 1) = some ⟨_, _, Arith.auswerten .sub (Zahl.literal (n : Int)) (Arith.auswerten .mul (Zahl.literal ((Nat.sqrt n : Nat) : Int)) (Zahl.literal ((Nat.sqrt n : Nat) : Int)))⟩ := by
    have hA : (frameR8 e ein aus frei n).temp (frei + 1) = some (diffPack n (Nat.sqrt n)) := by
      show Function.update _ (frei + 2) _ (frei + 1) = _
      rw [updateMiss _ _ _ _ (addNeLinks (by decide : (1 : Nat) ≠ 2))]
      show Function.update _ (frei + 3) _ (frei + 1) = _
      rw [updateMiss _ _ _ _ (addNeLinks (by decide : (1 : Nat) ≠ 3))]
      exact updateHit _ _ _
    show (((frameR8 e ein aus frei n).temp (frei + 1)).bind alsGanzzahl) = some ⟨_, _, Arith.auswerten .sub (Zahl.literal (n : Int)) (Arith.auswerten .mul (Zahl.literal ((Nat.sqrt n : Nat) : Int)) (Zahl.literal ((Nat.sqrt n : Nat) : Int)))⟩
    rw [hA]
    rfl
  have hb : (frameR8 e ein aus frei n).zahl (frei + 2) = some ⟨((Nat.sqrt n : Nat) : Int), ((Nat.sqrt n : Nat) : Int), Zahl.literal ((Nat.sqrt n : Nat) : Int)⟩ :=
    zahlOfNat _ _ _ (updateHit _ _ _)
  have g : (rightBlk ein aus frei)[45]? = some (.binaer .sub (frei + 1)) :=
    (rightSelAt ein aus frei 20).trans (by rfl)
  have step := schrittBinaer (rightBlk ein aus frei) (frameR8 e ein aus frei n) 45 (frei + 1) .sub _ _ (by rfl) ha hb g
  have e0 : (Schritt (rightBlk ein aus frei))^[1] (some (frameR8 e ein aus frei n)) =
      some (frameR9 e ein aus frei n) := by
    simpa only [Function.iterate_one] using! step
  exact laufFolge h88 e0

theorem selLinkR10 (ein aus frei n : Nat) (e : Rahmen)
    (hepc : e.pc = 25) (hes : e.temp (frei + 0) = some (natVal (Nat.sqrt n)))
    (heq : e.temp ein = some (natVal n)) (hein : ein < frei) (haus : aus < frei) :
    (Schritt (rightBlk ein aus frei))^[24] (some e) = some (frameR10 e ein aus frei n) := by
  have h99 := selLinkR9 ein aus frei n e hepc hes heq hein
  have hq : (frameR9 e ein aus frei n).temp (frei + 1) = some (diffSubPack n (Nat.sqrt n)) := updateHit _ _ _
  have g0 : (rightBlk ein aus frei)[46]? = some (.binden nameX (frei + 1)) :=
    (rightSelAt ein aus frei 21).trans (by rfl)
  have g1 : (rightBlk ein aus frei)[46 + 1]? = some (.lesen aus 0) :=
    (rightSelAt ein aus frei 22).trans (by rfl)
  have g2 : (rightBlk ein aus frei)[46 + 2]? = some (.blockEnde 1) :=
    (rightSelAt ein aus frei 23).trans (by rfl)
  have e0 := laufKopie _ _ 46 aus (frei + 1) _ (by rfl) hq g0 g1 g2
  exact laufFolge h99 e0

theorem selLinkR11 (ein aus frei n : Nat) (e : Rahmen)
    (hepc : e.pc = 25) (hes : e.temp (frei + 0) = some (natVal (Nat.sqrt n)))
    (heq : e.temp ein = some (natVal n)) (hein : ein < frei) (haus : aus < frei) :
    (Schritt (rightBlk ein aus frei))^[27] (some e) = some (frameR11 e ein aus frei n) := by
  have h1010 := selLinkR10 ein aus frei n e hepc hes heq hein haus
  have hq : (frameR10 e ein aus frei n).temp (frei + 3) = some (diffPack n (Nat.sqrt n)) := by
    show Function.update _ aus _ (frei + 3) = _
    rw [updateMiss _ _ _ _ (scratchNeAus (Nat.le_add_right frei 3) haus)]
    show Function.update _ (frei + 1) _ (frei + 3) = _
    rw [updateMiss _ _ _ _ (addNeLinks (by decide : (3 : Nat) ≠ 1))]
    show Function.update _ (frei + 2) _ (frei + 3) = _
    rw [updateMiss _ _ _ _ (addNeLinks (by decide : (3 : Nat) ≠ 2))]
    exact updateHit _ _ _
  have g0 : (rightBlk ein aus frei)[49]? = some (.binden nameX (frei + 3)) :=
    (rightSelAt ein aus frei 24).trans (by rfl)
  have g1 : (rightBlk ein aus frei)[49 + 1]? = some (.lesen (frei + 1) 0) :=
    (rightSelAt ein aus frei 25).trans (by rfl)
  have g2 : (rightBlk ein aus frei)[49 + 2]? = some (.blockEnde 1) :=
    (rightSelAt ein aus frei 26).trans (by rfl)
  have e0 := laufKopie _ _ 49 (frei + 1) (frei + 3) _ (by rfl) hq g0 g1 g2
  exact laufFolge h1010 e0

theorem selLinkR12 (ein aus frei n : Nat) (e : Rahmen)
    (hepc : e.pc = 25) (hes : e.temp (frei + 0) = some (natVal (Nat.sqrt n)))
    (heq : e.temp ein = some (natVal n)) (hein : ein < frei) (haus : aus < frei) :
    (Schritt (rightBlk ein aus frei))^[28] (some e) = some (frameR12 e ein aus frei n) := by
  have h1111 := selLinkR11 ein aus frei n e hepc hes heq hein haus
  have ha : (frameR11 e ein aus frei n).zahl (frei + 1) = some ⟨_, _, Arith.auswerten .sub (Zahl.literal (n : Int)) (Arith.auswerten .mul (Zahl.literal ((Nat.sqrt n : Nat) : Int)) (Zahl.literal ((Nat.sqrt n : Nat) : Int)))⟩ := by
    show (((frameR11 e ein aus frei n).temp (frei + 1)).bind alsGanzzahl) = _
    rw [show (frameR11 e ein aus frei n).temp (frei + 1) = some (diffPack n (Nat.sqrt n)) from updateHit _ _ _]
    rfl
  have hb : (frameR11 e ein aus frei n).zahl (frei + 2) = some ⟨((Nat.sqrt n : Nat) : Int), ((Nat.sqrt n : Nat) : Int), Zahl.literal ((Nat.sqrt n : Nat) : Int)⟩ := by
    have hA : (frameR11 e ein aus frei n).temp (frei + 2) = some (natVal (Nat.sqrt n)) := by
      show Function.update _ (frei + 1) _ (frei + 2) = _
      rw [updateMiss _ _ _ _ (addNeLinks (by decide : (2 : Nat) ≠ 1))]
      show Function.update _ aus _ (frei + 2) = _
      rw [updateMiss _ _ _ _ (scratchNeAus (Nat.le_add_right frei 2) haus)]
      show Function.update _ (frei + 1) _ (frei + 2) = _
      rw [updateMiss _ _ _ _ (addNeLinks (by decide : (2 : Nat) ≠ 1))]
      exact updateHit _ _ _
    exact zahlOfNat _ _ _ hA
  have g : (rightBlk ein aus frei)[52]? = some (.vergleichen .lt (frei + 1)) :=
    (rightSelAt ein aus frei 27).trans (by rfl)
  have step := schrittVergleichen (rightBlk ein aus frei) (frameR11 e ein aus frei n) 52 (frei + 1) .lt _ _ (by rfl) ha hb g
  have e0 : (Schritt (rightBlk ein aus frei))^[1] (some (frameR11 e ein aus frei n)) =
      some (frameR12 e ein aus frei n) := by
    simpa only [Function.iterate_one] using! step
  exact laufFolge h1111 e0

end Gabbro.Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer
