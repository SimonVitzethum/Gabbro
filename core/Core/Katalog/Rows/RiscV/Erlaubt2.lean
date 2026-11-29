/-
  File:      core/Core/Katalog/Rows/RiscV/Erlaubt2.lean
  Subject:   The remaining allowed outcomes of RVWMO (load buffering, message passing, write-read
             causality, IRIW, coherence and 2+2W), each exhibited as a consistent small execution
             over the shared event structure. The per-event facts are decided by finite case
             analysis; no checker or compiler is run on a source text.
-/
module

public import Core.Katalog.Rows.RiscV.Erlaubt

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph


/-! ## The Lb outcome of RVWMO -/

inductive LbEv where
  | iX | iY | rY | wX | rX | wY
  deriving DecidableEq, Repr

open LbEv

instance : Fintype LbEv where
  elems := {iX, iY, rY, wX, rX, wY}
  complete := by intro x; cases x <;> simp

abbrev LbLab : LbEv → Etikett Bool Nat
  | iX => ⟨.schreiben, false, .rlx, 0, 0⟩
  | iY => ⟨.schreiben, true, .rlx, 0, 0⟩
  | rY => ⟨.lesen, true, .rlx, 0, 0⟩
  | wX => ⟨.schreiben, false, .rlx, 0, 1⟩
  | rX => ⟨.lesen, false, .rlx, 0, 0⟩
  | wY => ⟨.schreiben, true, .rlx, 0, 1⟩

abbrev LbPo (a b : LbEv) : Prop := (a = iX ∧ b = iY) ∨ (a = iX ∧ b = rY) ∨ (a = iX ∧ b = wX) ∨ (a = iX ∧ b = rX) ∨ (a = iX ∧ b = wY) ∨ (a = iY ∧ b = rY) ∨ (a = iY ∧ b = wX) ∨ (a = iY ∧ b = rX) ∨ (a = iY ∧ b = wY) ∨ (a = rY ∧ b = wX) ∨ (a = rX ∧ b = wY)

abbrev LbRf (a b : LbEv) : Prop := (a = iY ∧ b = rY) ∨ (a = iX ∧ b = rX)

abbrev LbMo (a b : LbEv) : Prop := (a = iX ∧ b = wX) ∨ (a = iY ∧ b = wY)

abbrev LbGraph : Graph LbEv Bool Nat := ⟨LbLab, LbPo, LbRf, LbMo⟩

theorem LbWf : LbGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    show LbPo a b → LbPo b c → LbPo a c
    cases a <;> cases b <;> cases c <;> simp only [LbPo, reduceCtorEq, and_true, true_and, or_true, or_false, false_or, and_false, false_and, not_false_eq_true] at * <;> decide
  po_irrefl := by intro a; show ¬ LbPo a a; cases a <;> simp only [LbPo, reduceCtorEq, and_true, true_and, or_true, or_false, false_or, and_false, false_and, not_false_eq_true] at * <;> decide
  rf_schreibt := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_liest := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_ort := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_wert := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_eindeutig := by
    rintro w w' r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      first | exact h1.symm | exact absurd h2 (by decide)
  mo_schreibt := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨trivial, trivial⟩
  mo_ort := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  mo_trans := by
    intro a b c
    show LbMo a b → LbMo b c → LbMo a c
    cases a <;> cases b <;> cases c <;> decide
  mo_irrefl := by intro a; show ¬ LbMo a a; cases a <;> decide
  mo_total := by
    intro a b ha hb ho hne
    show LbMo a b ∨ LbMo b a
    cases a <;> cases b <;>
      first
        | decide
        | exact False.elim ha
        | exact False.elim hb
        | exact absurd rfl hne
        | (simp only [Graph.ort, LbGraph, LbLab, Bool.false_eq_true, Bool.true_eq_false] at ho; done)
  rmw_nicht_na := by
    intro a h
    cases a <;> simp only [Graph.istRmw, LbGraph, LbLab, reduceCtorEq] at h

def LbHart : LbEv → Nat
  | iX => 0
  | iY => 0
  | rY => 1
  | wX => 1
  | rX => 2
  | wY => 2

abbrev LbWelt : Welt LbEv := Welt.einfach LbHart

def LbRang : LbEv → Nat
  | iX => 0
  | iY => 0
  | rY => 1
  | wX => 2
  | rX => 1
  | wY => 2

theorem LbRb {r w : LbEv} (h : Graph.rb LbGraph r w) : (r = rX ∧ w = wX) ∨ (r = rY ∧ w = wY) := by
  rcases h with ⟨w', f, m, _⟩
  revert f m; cases w' <;> cases r <;> cases w <;> simp only [LbGraph, LbRf, LbMo] <;> decide

theorem LbPoLoc {a b : LbEv} (h : poLoc LbGraph LbWelt a b) : (a = iX ∧ b = wX) ∨ (a = iX ∧ b = rX) ∨ (a = iY ∧ b = rY) ∨ (a = iY ∧ b = wY) := by
  rcases h with ⟨p, o⟩
  revert p o; cases a <;> cases b <;> simp only [LbGraph, LbPo, LbLab, Graph.ort, LbWelt, Welt.einfach] <;> decide

theorem LbPpo {a b : LbEv} (h : ppo LbGraph LbWelt a b) : poLoc LbGraph LbWelt a b :=
  ppoNurPoLoc LbGraph LbWelt (by intro e; cases e <;> decide) (by intro e; cases e <;> decide)
    (by intro e f hd; exact hd) (by intro e f hd; exact hd)
    (by intro e f hd; exact hd) (by intro e f hd; exact hd)
    (by intro e hr; cases e <;> simp only [LbGraph, LbLab, Graph.istRmw, reduceCtorEq] at hr) h

theorem LbKonsistent : RvwmoKonsistent LbGraph LbWelt := by
  apply konsistentVonRang LbGraph LbWelt LbRang LbWf
  · intro a b h
    rcases h with hmo | hrf | hrb | hpo
    · rcases hmo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases LbRb hrb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases LbPoLoc hpo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro a b h
    rcases h with hmo | hrfe | hrb | hppo
    · rcases hmo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases hrfe with ⟨hrf, _⟩
      rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases LbRb hrb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases LbPpo hppo with hpol
      rcases LbPoLoc hpol with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro r w x hp
    exact False.elim hp

/-! ## The Mp outcome of RVWMO -/

inductive MpEv where
  | iX | iY | wd | wf | rF | rD
  deriving DecidableEq, Repr

open MpEv

instance : Fintype MpEv where
  elems := {iX, iY, wd, wf, rF, rD}
  complete := by intro x; cases x <;> simp

abbrev MpLab : MpEv → Etikett Bool Nat
  | iX => ⟨.schreiben, false, .rlx, 0, 0⟩
  | iY => ⟨.schreiben, true, .rlx, 0, 0⟩
  | wd => ⟨.schreiben, false, .rlx, 0, 1⟩
  | wf => ⟨.schreiben, true, .rlx, 0, 1⟩
  | rF => ⟨.lesen, true, .rlx, 1, 0⟩
  | rD => ⟨.lesen, false, .rlx, 0, 0⟩

abbrev MpPo (a b : MpEv) : Prop := (a = iX ∧ b = iY) ∨ (a = iX ∧ b = wd) ∨ (a = iX ∧ b = wf) ∨ (a = iX ∧ b = rF) ∨ (a = iX ∧ b = rD) ∨ (a = iY ∧ b = wd) ∨ (a = iY ∧ b = wf) ∨ (a = iY ∧ b = rF) ∨ (a = iY ∧ b = rD) ∨ (a = wd ∧ b = wf) ∨ (a = rF ∧ b = rD)

abbrev MpRf (a b : MpEv) : Prop := (a = wf ∧ b = rF) ∨ (a = iX ∧ b = rD)

abbrev MpMo (a b : MpEv) : Prop := (a = iX ∧ b = wd) ∨ (a = iY ∧ b = wf)

abbrev MpGraph : Graph MpEv Bool Nat := ⟨MpLab, MpPo, MpRf, MpMo⟩

theorem MpWf : MpGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    show MpPo a b → MpPo b c → MpPo a c
    cases a <;> cases b <;> cases c <;> decide
  po_irrefl := by intro a; show ¬ MpPo a a; cases a <;> decide
  rf_schreibt := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_liest := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_ort := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_wert := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_eindeutig := by
    rintro w w' r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      first | exact h1.symm | exact absurd h2 (by decide)
  mo_schreibt := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨trivial, trivial⟩
  mo_ort := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  mo_trans := by
    intro a b c
    show MpMo a b → MpMo b c → MpMo a c
    cases a <;> cases b <;> cases c <;> decide
  mo_irrefl := by intro a; show ¬ MpMo a a; cases a <;> decide
  mo_total := by
    intro a b ha hb ho hne
    show MpMo a b ∨ MpMo b a
    cases a <;> cases b <;>
      first
        | decide
        | exact False.elim ha
        | exact False.elim hb
        | exact absurd rfl hne
        | (simp only [Graph.ort, MpGraph, MpLab, Bool.false_eq_true, Bool.true_eq_false] at ho; done)
  rmw_nicht_na := by
    intro a h
    cases a <;> simp only [Graph.istRmw, MpGraph, MpLab, reduceCtorEq] at h

def MpHart : MpEv → Nat
  | iX => 0
  | iY => 0
  | wd => 1
  | wf => 1
  | rF => 2
  | rD => 2

abbrev MpWelt : Welt MpEv := Welt.einfach MpHart

def MpRang : MpEv → Nat
  | iX => 0
  | iY => 0
  | wd => 2
  | wf => 3
  | rF => 4
  | rD => 1

theorem MpRb {r w : MpEv} (h : Graph.rb MpGraph r w) : (r = rD ∧ w = wd) := by
  rcases h with ⟨w', f, m, _⟩
  revert f m; cases w' <;> cases r <;> cases w <;> simp only [MpGraph, MpRf, MpMo] <;> decide

theorem MpPoLoc {a b : MpEv} (h : poLoc MpGraph MpWelt a b) : (a = iX ∧ b = rD) ∨ (a = iY ∧ b = wf) ∨ (a = iY ∧ b = rF) ∨ (a = iX ∧ b = wd) := by
  rcases h with ⟨p, o⟩
  revert p o; cases a <;> cases b <;> simp only [MpGraph, MpPo, MpLab, Graph.ort, MpWelt, Welt.einfach] <;> decide

theorem MpPpo {a b : MpEv} (h : ppo MpGraph MpWelt a b) : poLoc MpGraph MpWelt a b :=
  ppoNurPoLoc MpGraph MpWelt (by intro e; cases e <;> decide) (by intro e; cases e <;> decide)
    (by intro e f hd; exact hd) (by intro e f hd; exact hd)
    (by intro e f hd; exact hd) (by intro e f hd; exact hd)
    (by intro e hr; cases e <;> simp only [MpGraph, MpLab, Graph.istRmw, reduceCtorEq] at hr) h

theorem MpKonsistent : RvwmoKonsistent MpGraph MpWelt := by
  apply konsistentVonRang MpGraph MpWelt MpRang MpWf
  · intro a b h
    rcases h with hmo | hrf | hrb | hpo
    · rcases hmo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases MpRb hrb with ⟨rfl, rfl⟩ <;> decide
    · rcases MpPoLoc hpo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro a b h
    rcases h with hmo | hrfe | hrb | hppo
    · rcases hmo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases hrfe with ⟨hrf, _⟩
      rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases MpRb hrb with ⟨rfl, rfl⟩ <;> decide
    · rcases MpPpo hppo with hpol
      rcases MpPoLoc hpol with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro r w x hp
    exact False.elim hp

/-! ## The Wrc outcome of RVWMO -/

inductive WrcEv where
  | ix | iy | wx | r1 | wy | r2 | r3
  deriving DecidableEq, Repr

open WrcEv

instance : Fintype WrcEv where
  elems := {ix, iy, wx, r1, wy, r2, r3}
  complete := by intro x; cases x <;> simp

abbrev WrcLab : WrcEv → Etikett Bool Nat
  | ix => ⟨.schreiben, false, .rlx, 0, 0⟩
  | iy => ⟨.schreiben, true, .rlx, 0, 0⟩
  | wx => ⟨.schreiben, false, .rlx, 0, 1⟩
  | r1 => ⟨.lesen, false, .rlx, 1, 0⟩
  | wy => ⟨.schreiben, true, .rlx, 0, 1⟩
  | r2 => ⟨.lesen, true, .rlx, 1, 0⟩
  | r3 => ⟨.lesen, false, .rlx, 0, 0⟩

abbrev WrcPo (a b : WrcEv) : Prop := (a = ix ∧ b = iy) ∨ (a = ix ∧ b = wx) ∨ (a = ix ∧ b = r1) ∨ (a = ix ∧ b = wy) ∨ (a = ix ∧ b = r2) ∨ (a = ix ∧ b = r3) ∨ (a = iy ∧ b = wx) ∨ (a = iy ∧ b = r1) ∨ (a = iy ∧ b = wy) ∨ (a = iy ∧ b = r2) ∨ (a = iy ∧ b = r3) ∨ (a = r1 ∧ b = wy) ∨ (a = r2 ∧ b = r3)

abbrev WrcRf (a b : WrcEv) : Prop := (a = wx ∧ b = r1) ∨ (a = wy ∧ b = r2) ∨ (a = ix ∧ b = r3)

abbrev WrcMo (a b : WrcEv) : Prop := (a = ix ∧ b = wx) ∨ (a = iy ∧ b = wy)

abbrev WrcGraph : Graph WrcEv Bool Nat := ⟨WrcLab, WrcPo, WrcRf, WrcMo⟩

theorem WrcWf : WrcGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    show WrcPo a b → WrcPo b c → WrcPo a c
    cases a <;> cases b <;> cases c <;> decide
  po_irrefl := by intro a; show ¬ WrcPo a a; cases a <;> decide
  rf_schreibt := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_liest := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_ort := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_wert := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_eindeutig := by
    rintro w w' r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      first | exact h1.symm | exact absurd h2 (by decide)
  mo_schreibt := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨trivial, trivial⟩
  mo_ort := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  mo_trans := by
    intro a b c
    show WrcMo a b → WrcMo b c → WrcMo a c
    cases a <;> cases b <;> cases c <;> decide
  mo_irrefl := by intro a; show ¬ WrcMo a a; cases a <;> decide
  mo_total := by
    intro a b ha hb ho hne
    show WrcMo a b ∨ WrcMo b a
    cases a <;> cases b <;>
      first
        | decide
        | exact False.elim ha
        | exact False.elim hb
        | exact absurd rfl hne
        | (simp only [Graph.ort, WrcGraph, WrcLab, Bool.false_eq_true, Bool.true_eq_false] at ho; done)
  rmw_nicht_na := by
    intro a h
    cases a <;> simp only [Graph.istRmw, WrcGraph, WrcLab, reduceCtorEq] at h

def WrcHart : WrcEv → Nat
  | ix => 0
  | iy => 0
  | wx => 1
  | r1 => 2
  | wy => 2
  | r2 => 3
  | r3 => 3

abbrev WrcWelt : Welt WrcEv := Welt.einfach WrcHart

def WrcRang : WrcEv → Nat
  | ix => 0
  | iy => 0
  | wx => 2
  | r1 => 3
  | wy => 4
  | r2 => 5
  | r3 => 1

theorem WrcRb {r w : WrcEv} (h : Graph.rb WrcGraph r w) : (r = r3 ∧ w = wx) := by
  rcases h with ⟨w', f, m, _⟩
  revert f m; cases w' <;> cases r <;> cases w <;> simp only [WrcGraph, WrcRf, WrcMo] <;> decide

theorem WrcPoLoc {a b : WrcEv} (h : poLoc WrcGraph WrcWelt a b) : (a = ix ∧ b = r3) ∨ (a = iy ∧ b = wy) ∨ (a = ix ∧ b = wx) ∨ (a = iy ∧ b = r2) ∨ (a = ix ∧ b = r1) := by
  rcases h with ⟨p, o⟩
  revert p o; cases a <;> cases b <;> simp only [WrcGraph, WrcPo, WrcLab, Graph.ort, WrcWelt, Welt.einfach] <;> decide

theorem WrcPpo {a b : WrcEv} (h : ppo WrcGraph WrcWelt a b) : poLoc WrcGraph WrcWelt a b :=
  ppoNurPoLoc WrcGraph WrcWelt (by intro e; cases e <;> decide) (by intro e; cases e <;> decide)
    (by intro e f hd; exact hd) (by intro e f hd; exact hd)
    (by intro e f hd; exact hd) (by intro e f hd; exact hd)
    (by intro e hr; cases e <;> simp only [WrcGraph, WrcLab, Graph.istRmw, reduceCtorEq] at hr) h

theorem WrcKonsistent : RvwmoKonsistent WrcGraph WrcWelt := by
  apply konsistentVonRang WrcGraph WrcWelt WrcRang WrcWf
  · intro a b h
    rcases h with hmo | hrf | hrb | hpo
    · rcases hmo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases WrcRb hrb with ⟨rfl, rfl⟩ <;> decide
    · rcases WrcPoLoc hpo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro a b h
    rcases h with hmo | hrfe | hrb | hppo
    · rcases hmo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases hrfe with ⟨hrf, _⟩
      rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases WrcRb hrb with ⟨rfl, rfl⟩ <;> decide
    · rcases WrcPpo hppo with hpol
      rcases WrcPoLoc hpol with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro r w x hp
    exact False.elim hp


/-- **Load buffering is allowed** without a dependency or fence: each load reads the initial value
    while its store is later in program order. -/
def LbErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (W : Welt E), RvwmoKonsistent G W ∧
    ∃ r₁ w₁ r₂ w₂ : E, G.po r₁ w₁ ∧ G.po r₂ w₂ ∧ G.rb r₁ w₂ ∧ G.rb r₂ w₁

theorem lb_erlaubt : LbErlaubtAussage := by
  refine ⟨LbEv, Bool, Nat, LbGraph, LbWelt, LbKonsistent, rY, wX, rX, wY, ?_, ?_, ?_, ?_⟩
  · show LbPo rY wX; decide
  · show LbPo rX wY; decide
  · exact ⟨iY, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, by decide⟩
  · exact ⟨iX, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, by decide⟩

/-- **Message passing with relaxed accesses is allowed:** the flag read observes the flag write,
    the later data read still observes the initial data. -/
def MpErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (W : Welt E), RvwmoKonsistent G W ∧
    ∃ wd wf rf' rd : E, G.po wd wf ∧ G.rf wf rf' ∧ G.po rf' rd ∧ G.rb rd wd

theorem mp_erlaubt : MpErlaubtAussage := by
  refine ⟨MpEv, Bool, Nat, MpGraph, MpWelt, MpKonsistent, wd, wf, rF, rD, ?_, ?_, ?_, ?_⟩
  · show MpPo wd wf; decide
  · show MpRf wf rF; decide
  · show MpPo rF rD; decide
  · exact ⟨iX, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, by decide⟩

/-- **Write-read causality is allowed** without acquire annotations or dependencies. -/
def WrcErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (W : Welt E), RvwmoKonsistent G W ∧
    ∃ wx r1 wy r2 r3 : E,
      G.rf wx r1 ∧ G.po r1 wy ∧ G.rf wy r2 ∧ G.po r2 r3 ∧ G.rb r3 wx

theorem wrc_erlaubt : WrcErlaubtAussage := by
  refine ⟨WrcEv, Bool, Nat, WrcGraph, WrcWelt, WrcKonsistent, wx, r1, wy, r2, r3, ?_, ?_, ?_, ?_, ?_⟩
  · show WrcRf wx r1; decide
  · show WrcPo r1 wy; decide
  · show WrcRf wy r2; decide
  · show WrcPo r2 r3; decide
  · exact ⟨ix, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, by decide⟩

end Gabbro.Core.Katalog.Rows.RiscV
