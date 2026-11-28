module

public import Core.Beobachtung.Unentscheidbar.Simulation.Projektion.LeftAuswahl

@[expose] public section

namespace Gabbro.Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

theorem selJumpT (ein aus frei n : Nat) (e : Rahmen)
    (hepc : e.pc = 25) (hes : e.temp (frei + 0) = some (natVal (Nat.sqrt n)))
    (heq : e.temp ein = some (natVal n)) (hein : ein < frei) (haus : aus < frei)
    (h : n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n) :
    (Schritt (leftBlk ein aus frei))^[22] (some e) =
      some (frameL10t e ein aus frei n) := by
  have hpre := selLink9 ein aus frei n e hepc hes heq hein haus
  have hbool : cmpBoolLeft (Nat.sqrt n) n = true := by
    have e1 : cmpBoolLeft (Nat.sqrt n) n =
        decide (n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n) := by
      simp only [cmpBoolLeft, Compare.eval, decideDlt _ _ (Nat.sqrt_le n)]
    rw [e1]
    exact decide_eq_true h
  have g : (leftBlk ein aus frei)[46]? = some (.springeWenn (frei + 1) true 4) :=
    (leftSelAt ein aus frei 21).trans (by rfl)
  have step := schrittSpringeWennWahr (leftBlk ein aus frei) (frameL9 e ein aus frei n) 46
      (frei + 1) true (cmpBoolLeft (Nat.sqrt n) n) 4 (by rfl) (updateHit _ _ _) hbool g
  have e0 : (Schritt (leftBlk ein aus frei))^[1] (some (frameL9 e ein aus frei n)) =
      some (frameL10t e ein aus frei n) := by
    simpa only [Function.iterate_one] using! step
  exact laufFolge hpre e0

theorem selJumpE (ein aus frei n : Nat) (e : Rahmen)
    (hepc : e.pc = 25) (hes : e.temp (frei + 0) = some (natVal (Nat.sqrt n)))
    (heq : e.temp ein = some (natVal n)) (hein : ein < frei) (haus : aus < frei)
    (h : ¬ (n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n)) :
    (Schritt (leftBlk ein aus frei))^[22] (some e) =
      some (frameL10e e ein aus frei n) := by
  have hpre := selLink9 ein aus frei n e hepc hes heq hein haus
  have hbool : cmpBoolLeft (Nat.sqrt n) n ≠ true := by
    have e1 : cmpBoolLeft (Nat.sqrt n) n =
        decide (n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n) := by
      simp only [cmpBoolLeft, Compare.eval, decideDlt _ _ (Nat.sqrt_le n)]
    have e2 : decide (n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n) = false :=
      decide_eq_false h
    rw [e1, e2]
    exact Bool.false_ne_true
  have g : (leftBlk ein aus frei)[46]? = some (.springeWenn (frei + 1) true 4) :=
    (leftSelAt ein aus frei 21).trans (by rfl)
  have step := schrittSpringeWennFalsch (leftBlk ein aus frei) (frameL9 e ein aus frei n) 46
      (frei + 1) true (cmpBoolLeft (Nat.sqrt n) n) 4 (by rfl) (updateHit _ _ _) hbool g
  have e0 : (Schritt (leftBlk ein aus frei))^[1] (some (frameL9 e ein aus frei n)) =
      some (frameL10e e ein aus frei n) := by
    simpa only [Function.iterate_one] using! step
  exact laufFolge hpre e0

theorem selElseRun (ein aus frei n : Nat) (e : Rahmen)
    (hepc : e.pc = 25) (hes : e.temp (frei + 0) = some (natVal (Nat.sqrt n)))
    (heq : e.temp ein = some (natVal n)) (hein : ein < frei) (haus : aus < frei)
    (h : ¬ (n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n)) :
    (Schritt (leftBlk ein aus frei))^[25] (some e) =
      some (frameL11e e ein aus frei n) := by
  have hpre := selJumpE ein aus frei n e hepc hes heq hein haus h
  have hne0 : (frei + 0) ≠ aus := Ne.symm (Nat.ne_of_lt (by simpa only [Nat.add_zero] using haus))
  have g0 : (leftBlk ein aus frei)[47]? = some (.binden nameX (frei + 0)) :=
    (leftSelAt ein aus frei 22).trans (by rfl)
  have g1 : (leftBlk ein aus frei)[47 + 1]? = some (.lesen aus 0) :=
    (leftSelAt ein aus frei 23).trans (by rfl)
  have g2 : (leftBlk ein aus frei)[47 + 2]? = some (.blockEnde 1) :=
    (leftSelAt ein aus frei 24).trans (by rfl)
  have hq : (frameL10e e ein aus frei n).temp (frei + 0) = some (natVal (Nat.sqrt n)) := by
    show Function.update _ (frei + 1) _ (frei + 0) = _
    rw [updateMiss _ _ _ _ (addNeLinks (by decide : (0 : Nat) ≠ 1))]
    show Function.update _ (frei + 2) _ (frei + 0) = _
    rw [updateMiss _ _ _ _ (addNeLinks (by decide : (0 : Nat) ≠ 2))]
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
  have e0 := laufKopie _ _ 47 aus (frei + 0) _ (by rfl) hq g0 g1 g2
  exact laufFolge hpre e0

/-- Preservation through the shared selection prefix. -/
theorem presSelPrefix (ein aus frei n : Nat) (e : Rahmen) (t : Nat)
    (ht : t < frei) (hne : t ≠ aus) :
    (frameL9 e ein aus frei n).temp t = e.temp t := by
  have e1 : (frameL9 e ein aus frei n).temp t = (frameL8 e ein aus frei n).temp t := by
    show Function.update _ (frei + 1) _ t = _
    rw [updateMiss _ _ _ _ (ltNeAdd ht)]
  have e2 : (frameL8 e ein aus frei n).temp t = (frameL7 e ein aus frei n).temp t := by
    show Function.update _ (frei + 2) _ t = _
    rw [updateMiss _ _ _ _ (ltNeAdd ht)]
  have e3 : (frameL7 e ein aus frei n).temp t = (frameL6 e ein aus frei n).temp t := by
    show Function.update _ aus _ t = _
    rw [updateMiss _ _ _ _ hne]
  have e4 : (frameL6 e ein aus frei n).temp t = (frameL5 e ein aus frei n).temp t := by
    show Function.update _ (frei + 1) _ t = _
    rw [updateMiss _ _ _ _ (ltNeAdd ht)]
  have e5 : (frameL5 e ein aus frei n).temp t = (frameL4 e ein aus frei n).temp t := by
    show Function.update _ (frei + 1) _ t = _
    rw [updateMiss _ _ _ _ (ltNeAdd ht)]
  have e6 : (frameL4 e ein aus frei n).temp t = (frameL3 e ein aus frei n).temp t := by
    show Function.update _ (frei + 2) _ t = _
    rw [updateMiss _ _ _ _ (ltNeAdd ht)]
  have e7 : (frameL3 e ein aus frei n).temp t = (frameL2 e ein aus frei n).temp t := by
    show Function.update _ (frei + 1) _ t = _
    rw [updateMiss _ _ _ _ (ltNeAdd ht)]
  have e8 : (frameL2 e ein aus frei n).temp t = (frameL1 e ein aus frei n).temp t := by
    show Function.update _ (frei + 2) _ t = _
    rw [updateMiss _ _ _ _ (ltNeAdd ht)]
  have e9 : (frameL1 e ein aus frei n).temp t = e.temp t := by
    show Function.update _ (frei + 1) _ t = _
    rw [updateMiss _ _ _ _ (ltNeAdd ht)]
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]

/-- Preservation through the selection for the then-branch. -/
theorem presSelT (ein aus frei n : Nat) (e : Rahmen) (t : Nat)
    (ht : t < frei) (hne : t ≠ aus) :
    (frameL10t e ein aus frei n).temp t = e.temp t := by
  have e1 : (frameL10t e ein aus frei n).temp t = (frameL9 e ein aus frei n).temp t := rfl
  rw [e1, presSelPrefix ein aus frei n e t ht hne]

/-- Preservation through the selection for the else-branch. -/
theorem presSelE (ein aus frei n : Nat) (e : Rahmen) (t : Nat)
    (ht : t < frei) (hne : t ≠ aus) :
    (frameL11e e ein aus frei n).temp t = e.temp t := by
  have e1 : (frameL11e e ein aus frei n).temp t = (frameL10e e ein aus frei n).temp t := by
    show Function.update _ aus _ t = _
    rw [updateMiss _ _ _ _ hne]
  have e2 : (frameL10e e ein aus frei n).temp t = (frameL9 e ein aus frei n).temp t := rfl
  rw [e1, e2, presSelPrefix ein aus frei n e t ht hne]

/-- Then-branch arrival: loop exit composed with the difference selection. -/
theorem leftArrivalThen (ein aus frei n : Nat) (r : Rahmen)
    (hpc : r.pc = 0) (hr : r.temp ein = some (natVal n))
    (hein : ein < frei) (haus : aus < frei) (hunters : ein ≠ aus)
    (hcond : n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n) :
    ∃ k r', (Schritt (leftBlk ein aus frei))^[k] (some r) = some r' ∧
      r'.pc = 50 ∧ r'.temp aus = some (natVal ((Nat.unpair n).1)) ∧
      (∀ t, t < frei → t ≠ aus → r'.temp t = r.temp t) ∧
      r'.lokale = r.lokale ∧ r'.rueckgabe = r.rueckgabe ∧ r'.stopp = r.stopp := by
  obtain ⟨kL, rE, hrunL, hpcL, hsqrtL, hpresL, hlokL, hrueckL, hstoppL, hkL⟩ :=
    sqrtSchleife ein frei n r (leftSel ein aus frei) hpc hr hein
  have hrunL' : (Schritt (leftBlk ein aus frei))^[kL] (some r) = some rE := hrunL
  have heqE : rE.temp ein = some (natVal n) := by
    rw [hpresL _ hein]
    exact hr
  have hsqrt : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hrunT := selJumpT ein aus frei n rE hpcL hsqrtL heqE hein haus hcond
  have hausT : (frameL10t rE ein aus frei n).temp aus =
      some (natVal ((Nat.unpair n).1)) := by
    have hcast := packSubCast (Nat.sqrt n) n hsqrt
    have hget : (frameL10t rE ein aus frei n).temp aus =
        some (Ganzzahl.pack ⟨_, _, Arith.auswerten .sub (Zahl.literal (n : Int))
          (Arith.auswerten .mul (Zahl.literal ((Nat.sqrt n : Nat) : Int))
            (Zahl.literal ((Nat.sqrt n : Nat) : Int)))⟩) := by
      show Function.update _ (frei + 1) _ aus = _
      rw [updateMiss _ _ _ _ (ltNeAdd haus)]
      show Function.update _ (frei + 2) _ aus = _
      rw [updateMiss _ _ _ _ (ltNeAdd haus)]
      show Function.update _ aus _ aus = _
      exact updateHit _ _ _
    rw [hget, hcast, hunLeft n, if_pos hcond]
  have hrun : (Schritt (leftBlk ein aus frei))^[kL + 22] (some r) =
      some (frameL10t rE ein aus frei n) := by
    rw [Nat.add_comm kL 22]
    exact laufFolge hrunL' hrunT
  have hpc' : (frameL10t rE ein aus frei n).pc = 50 := by
    show (frameL10t rE ein aus frei n).pc = (leftBlk ein aus frei).length
    rw [leftBlkLaenge]
    rfl
  refine ⟨kL + 22, _, hrun, hpc', hausT, ?_, ?_, ?_, ?_⟩
  · intro t ht hne
    rw [presSelT ein aus frei n rE t ht hne, hpresL t ht]
  · exact hlokL
  · exact hrueckL
  · exact hstoppL

/-- Else-branch arrival: loop exit composed with the root selection. -/
theorem leftArrivalElse (ein aus frei n : Nat) (r : Rahmen)
    (hpc : r.pc = 0) (hr : r.temp ein = some (natVal n))
    (hein : ein < frei) (haus : aus < frei) (hunters : ein ≠ aus)
    (hcond : ¬ (n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n)) :
    ∃ k r', (Schritt (leftBlk ein aus frei))^[k] (some r) = some r' ∧
      r'.pc = 50 ∧ r'.temp aus = some (natVal ((Nat.unpair n).1)) ∧
      (∀ t, t < frei → t ≠ aus → r'.temp t = r.temp t) ∧
      r'.lokale = r.lokale ∧ r'.rueckgabe = r.rueckgabe ∧ r'.stopp = r.stopp := by
  obtain ⟨kL, rE, hrunL, hpcL, hsqrtL, hpresL, hlokL, hrueckL, hstoppL, hkL⟩ :=
    sqrtSchleife ein frei n r (leftSel ein aus frei) hpc hr hein
  have hrunL' : (Schritt (leftBlk ein aus frei))^[kL] (some r) = some rE := hrunL
  have heqE : rE.temp ein = some (natVal n) := by
    rw [hpresL _ hein]
    exact hr
  have hrunE := selElseRun ein aus frei n rE hpcL hsqrtL heqE hein haus hcond
  have hausE : (frameL11e rE ein aus frei n).temp aus =
      some (natVal ((Nat.unpair n).1)) := by
    have hget : (frameL11e rE ein aus frei n).temp aus = some (natVal (Nat.sqrt n)) :=
      updateHit _ _ _
    rw [hget, hunLeft n, if_neg hcond]
  have hrun : (Schritt (leftBlk ein aus frei))^[kL + 25] (some r) =
      some (frameL11e rE ein aus frei n) := by
    rw [Nat.add_comm kL 25]
    exact laufFolge hrunL' hrunE
  have hpc' : (frameL11e rE ein aus frei n).pc = 50 := by
    show (frameL11e rE ein aus frei n).pc = (leftBlk ein aus frei).length
    rw [leftBlkLaenge]
    rfl
  refine ⟨kL + 25, _, hrun, hpc', hausE, ?_, ?_, ?_, ?_⟩
  · intro t ht hne
    rw [presSelE ein aus frei n rE t ht hne, hpresL t ht]
  · exact hlokL
  · exact hrueckL
  · exact hstoppL

/-- The left-projection block is correct in the block-lemma sense. -/
theorem blockLeft (ein aus frei : Nat) (hein : ein < frei) (haus : aus < frei)
    (hunters : ein ≠ aus) :
    BlockKorrekt (leftBlk ein aus frei) .left ein aus frei := by
  unfold BlockKorrekt
  apply And.intro hein
  apply And.intro haus
  apply And.intro hunters
  intro n r hpc hr
  refine ⟨?_, ?_⟩
  · intro a ha
    have ha0 : a = (Nat.unpair n).1 := by
      have h0 : Part.some ((Nat.unpair n).1) = Part.some a := by
        change Part.some ((Nat.unpair n).1) = Part.some a at ha
        exact ha
      exact (Part.some_injective h0).symm
    subst ha0
    by_cases hcond : n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n
    · obtain ⟨k, r', hrun, hpc', haus', hpres, hlok, hrueck, hstopp⟩ :=
        leftArrivalThen ein aus frei n r hpc hr hein haus hunters hcond
      exact ⟨k, r', hrun, hpc', haus', hpres, hlok, hrueck, hstopp⟩
    · obtain ⟨k, r', hrun, hpc', haus', hpres, hlok, hrueck, hstopp⟩ :=
        leftArrivalElse ein aus frei n r hpc hr hein haus hunters hcond
      exact ⟨k, r', hrun, hpc', haus', hpres, hlok, hrueck, hstopp⟩
  · intro k r' hk hpc'
    by_cases hcond : n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n
    · obtain ⟨kT, rT, hrunT, hpcT, hausT, hpresT, hlokT, hrueckT, hstoppT⟩ :=
        leftArrivalThen ein aus frei n r hpc hr hein haus hunters hcond
      rcases lt_trichotomy k kT with h | h | h
      · exfalso
        exact laufStirbtNach _ _ _ _ _ _ hk hpc' hrunT h
      · subst h
        have heq : r' = rT := Option.some.inj (hk.symm.trans hrunT)
        subst heq
        have heval : Nat.Partrec.Code.eval .left n = Part.some ((Nat.unpair n).1) := rfl
        exact ⟨(Nat.unpair n).1, heval, hausT, hpresT, hlokT, hrueckT, hstoppT⟩
      · exfalso
        exact laufStirbtNach _ _ kT k _ _ hrunT hpcT hk h
    · obtain ⟨kE, rE, hrunE, hpcE, hausE, hpresE, hlokE, hrueckE, hstoppE⟩ :=
        leftArrivalElse ein aus frei n r hpc hr hein haus hunters hcond
      rcases lt_trichotomy k kE with h | h | h
      · exfalso
        exact laufStirbtNach _ _ _ _ _ _ hk hpc' hrunE h
      · subst h
        have heq : r' = rE := Option.some.inj (hk.symm.trans hrunE)
        subst heq
        have heval : Nat.Partrec.Code.eval .left n = Part.some ((Nat.unpair n).1) := rfl
        exact ⟨(Nat.unpair n).1, heval, hausE, hpresE, hlokE, hrueckE, hstoppE⟩
      · exfalso
        exact laufStirbtNach _ _ kE k _ _ hrunE hpcE hk h

end Gabbro.Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer
