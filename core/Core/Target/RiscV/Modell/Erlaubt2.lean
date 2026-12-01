/-
  File:      core/Core/Target/RiscV/Modell/Erlaubt2.lean
  Subject:   The remaining allowed outcomes of RVWMO (load buffering, message passing, write-read
             causality, IRIW, coherence and 2+2W), each exhibited as a consistent small execution
             over the shared event structure. The per-event facts are decided by finite case
             analysis; no checker or compiler is run on a source text.
-/
module

public import Core.Target.RiscV.Modell.Erlaubt

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph


/-! ## The Lb outcome of RVWMO -/

inductive LbEv where
  | iX | iY | rY | wX | rX | wY
  deriving DecidableEq, Repr


instance : Fintype LbEv where
  elems := {LbEv.iX, LbEv.iY, LbEv.rY, LbEv.wX, LbEv.rX, LbEv.wY}
  complete := by intro x; cases x <;> simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_true, true_or, false_or]

abbrev LbLab : LbEv → Etikett Bool Nat
  | LbEv.iX => ⟨.schreiben, false, .rlx, 0, 0⟩
  | LbEv.iY => ⟨.schreiben, true, .rlx, 0, 0⟩
  | LbEv.rY => ⟨.lesen, true, .rlx, 0, 0⟩
  | LbEv.wX => ⟨.schreiben, false, .rlx, 0, 1⟩
  | LbEv.rX => ⟨.lesen, false, .rlx, 0, 0⟩
  | LbEv.wY => ⟨.schreiben, true, .rlx, 0, 1⟩

abbrev LbPo (a b : LbEv) : Prop := (a = LbEv.iX ∧ b = LbEv.iY) ∨ (a = LbEv.iX ∧ b = LbEv.rY) ∨ (a = LbEv.iX ∧ b = LbEv.wX) ∨ (a = LbEv.iX ∧ b = LbEv.rX) ∨ (a = LbEv.iX ∧ b = LbEv.wY) ∨ (a = LbEv.iY ∧ b = LbEv.rY) ∨ (a = LbEv.iY ∧ b = LbEv.wX) ∨ (a = LbEv.iY ∧ b = LbEv.rX) ∨ (a = LbEv.iY ∧ b = LbEv.wY) ∨ (a = LbEv.rY ∧ b = LbEv.wX) ∨ (a = LbEv.rX ∧ b = LbEv.wY)

abbrev LbRf (a b : LbEv) : Prop := (a = LbEv.iY ∧ b = LbEv.rY) ∨ (a = LbEv.iX ∧ b = LbEv.rX)

abbrev LbMo (a b : LbEv) : Prop := (a = LbEv.iX ∧ b = LbEv.wX) ∨ (a = LbEv.iY ∧ b = LbEv.wY)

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
  rf_wert := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp only [LbGraph, LbLab]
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
  | LbEv.iX => 0
  | LbEv.iY => 0
  | LbEv.rY => 1
  | LbEv.wX => 1
  | LbEv.rX => 2
  | LbEv.wY => 2

abbrev LbWelt : Welt LbEv := Welt.einfach LbHart

def LbRang : LbEv → Nat
  | LbEv.iX => 0
  | LbEv.iY => 0
  | LbEv.rY => 1
  | LbEv.wX => 2
  | LbEv.rX => 1
  | LbEv.wY => 2

theorem LbRb {r w : LbEv} (h : Graph.rb LbGraph r w) : (r = LbEv.rX ∧ w = LbEv.wX) ∨ (r = LbEv.rY ∧ w = LbEv.wY) := by
  rcases h with ⟨w', f, m, _⟩
  revert f m; cases w' <;> cases r <;> cases w <;> simp only [LbGraph, LbRf, LbMo] <;> decide

theorem LbPoLoc {a b : LbEv} (h : poLoc LbGraph LbWelt a b) : (a = LbEv.iX ∧ b = LbEv.rX) ∨ (a = LbEv.iY ∧ b = LbEv.rY) ∨ (a = LbEv.iY ∧ b = LbEv.wY) ∨ (a = LbEv.iX ∧ b = LbEv.wX) := by
  rcases h with ⟨p, o⟩
  revert p o; cases a <;> cases b <;> simp only [LbGraph, LbPo, LbLab, Graph.ort, LbWelt, Welt.einfach, reduceCtorEq, and_true, true_and, or_true, or_false, false_or, and_false, false_and, not_false_eq_true] <;> decide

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


/-- **Load buffering is allowed** without a dependency or fence: each load reads the initial value
    while its store is later in program order. -/
def LbErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (W : Welt E), RvwmoKonsistent G W ∧
    ∃ r₁V w₁V r₂V w₂V : E, G.po r₁V w₁V ∧ G.po r₂V w₂V ∧ G.rb r₁V w₂V ∧ G.rb r₂V w₁V

theorem lb_erlaubt : LbErlaubtAussage := by
  refine ⟨LbEv, Bool, Nat, LbGraph, LbWelt, LbKonsistent, LbEv.rY, LbEv.wX, LbEv.rX, LbEv.wY, ?_, ?_, ?_, ?_⟩
  · show LbPo LbEv.rY LbEv.wX; decide
  · show LbPo LbEv.rX LbEv.wY; decide
  · exact ⟨LbEv.iY, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, by decide⟩
  · exact ⟨LbEv.iX, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, by decide⟩

/-! ## The Mp outcome of RVWMO -/

inductive MpEv where
  | iX | iY | wd | wf | rF | rD
  deriving DecidableEq, Repr


instance : Fintype MpEv where
  elems := {MpEv.iX, MpEv.iY, MpEv.wd, MpEv.wf, MpEv.rF, MpEv.rD}
  complete := by intro x; cases x <;> simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_true, true_or, false_or]

abbrev MpLab : MpEv → Etikett Bool Nat
  | MpEv.iX => ⟨.schreiben, false, .rlx, 0, 0⟩
  | MpEv.iY => ⟨.schreiben, true, .rlx, 0, 0⟩
  | MpEv.wd => ⟨.schreiben, false, .rlx, 0, 1⟩
  | MpEv.wf => ⟨.schreiben, true, .rlx, 0, 1⟩
  | MpEv.rF => ⟨.lesen, true, .rlx, 1, 0⟩
  | MpEv.rD => ⟨.lesen, false, .rlx, 0, 0⟩

abbrev MpPo (a b : MpEv) : Prop := (a = MpEv.iX ∧ b = MpEv.iY) ∨ (a = MpEv.iX ∧ b = MpEv.wd) ∨ (a = MpEv.iX ∧ b = MpEv.wf) ∨ (a = MpEv.iX ∧ b = MpEv.rF) ∨ (a = MpEv.iX ∧ b = MpEv.rD) ∨ (a = MpEv.iY ∧ b = MpEv.wd) ∨ (a = MpEv.iY ∧ b = MpEv.wf) ∨ (a = MpEv.iY ∧ b = MpEv.rF) ∨ (a = MpEv.iY ∧ b = MpEv.rD) ∨ (a = MpEv.wd ∧ b = MpEv.wf) ∨ (a = MpEv.rF ∧ b = MpEv.rD)

abbrev MpRf (a b : MpEv) : Prop := (a = MpEv.wf ∧ b = MpEv.rF) ∨ (a = MpEv.iX ∧ b = MpEv.rD)

abbrev MpMo (a b : MpEv) : Prop := (a = MpEv.iX ∧ b = MpEv.wd) ∨ (a = MpEv.iY ∧ b = MpEv.wf)

abbrev MpGraph : Graph MpEv Bool Nat := ⟨MpLab, MpPo, MpRf, MpMo⟩

theorem MpWf : MpGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    show MpPo a b → MpPo b c → MpPo a c
    cases a <;> cases b <;> cases c <;> simp only [MpPo, reduceCtorEq, and_true, true_and, or_true, or_false, false_or, and_false, false_and, not_false_eq_true] at * <;> decide
  po_irrefl := by intro a; show ¬ MpPo a a; cases a <;> simp only [MpPo, reduceCtorEq, and_true, true_and, or_true, or_false, false_or, and_false, false_and, not_false_eq_true] at * <;> decide
  rf_schreibt := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_liest := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_ort := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_wert := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp only [MpGraph, MpLab]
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
  | MpEv.iX => 0
  | MpEv.iY => 0
  | MpEv.wd => 1
  | MpEv.wf => 1
  | MpEv.rF => 2
  | MpEv.rD => 2

abbrev MpWelt : Welt MpEv := Welt.einfach MpHart

def MpRang : MpEv → Nat
  | MpEv.iX => 0
  | MpEv.iY => 0
  | MpEv.wd => 2
  | MpEv.wf => 3
  | MpEv.rF => 4
  | MpEv.rD => 1

theorem MpRb {r w : MpEv} (h : Graph.rb MpGraph r w) : (r = MpEv.rD ∧ w = MpEv.wd) := by
  rcases h with ⟨w', f, m, _⟩
  revert f m; cases w' <;> cases r <;> cases w <;> simp only [MpGraph, MpRf, MpMo] <;> decide

theorem MpPoLoc {a b : MpEv} (h : poLoc MpGraph MpWelt a b) : (a = MpEv.iY ∧ b = MpEv.rF) ∨ (a = MpEv.iY ∧ b = MpEv.wf) ∨ (a = MpEv.iX ∧ b = MpEv.rD) ∨ (a = MpEv.iX ∧ b = MpEv.wd) := by
  rcases h with ⟨p, o⟩
  revert p o; cases a <;> cases b <;> simp only [MpGraph, MpPo, MpLab, Graph.ort, MpWelt, Welt.einfach, reduceCtorEq, and_true, true_and, or_true, or_false, false_or, and_false, false_and, not_false_eq_true] <;> decide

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


/-- **Message passing with relaxed accesses is allowed:** the flag read observes the flag write,
    the later data read still observes the initial data. -/
def MpErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (W : Welt E), RvwmoKonsistent G W ∧
    ∃ wdV wfV rfV rdV : E, G.po wdV wfV ∧ G.rf wfV rfV ∧ G.po rfV rdV ∧ G.rb rdV wdV

theorem mp_erlaubt : MpErlaubtAussage := by
  refine ⟨MpEv, Bool, Nat, MpGraph, MpWelt, MpKonsistent, MpEv.wd, MpEv.wf, MpEv.rF, MpEv.rD, ?_, ?_, ?_, ?_⟩
  · show MpPo MpEv.wd MpEv.wf; decide
  · show MpRf MpEv.wf MpEv.rF; decide
  · show MpPo MpEv.rF MpEv.rD; decide
  · exact ⟨MpEv.iX, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, by decide⟩

/-! ## The Wrc outcome of RVWMO -/

inductive WrcEv where
  | ix | iy | wx | r1 | wy | r2 | r3
  deriving DecidableEq, Repr


instance : Fintype WrcEv where
  elems := {WrcEv.ix, WrcEv.iy, WrcEv.wx, WrcEv.r1, WrcEv.wy, WrcEv.r2, WrcEv.r3}
  complete := by intro x; cases x <;> simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_true, true_or, false_or]

abbrev WrcLab : WrcEv → Etikett Bool Nat
  | WrcEv.ix => ⟨.schreiben, false, .rlx, 0, 0⟩
  | WrcEv.iy => ⟨.schreiben, true, .rlx, 0, 0⟩
  | WrcEv.wx => ⟨.schreiben, false, .rlx, 0, 1⟩
  | WrcEv.r1 => ⟨.lesen, false, .rlx, 1, 0⟩
  | WrcEv.wy => ⟨.schreiben, true, .rlx, 0, 1⟩
  | WrcEv.r2 => ⟨.lesen, true, .rlx, 1, 0⟩
  | WrcEv.r3 => ⟨.lesen, false, .rlx, 0, 0⟩

abbrev WrcPo (a b : WrcEv) : Prop := (a = WrcEv.ix ∧ b = WrcEv.iy) ∨ (a = WrcEv.ix ∧ b = WrcEv.wx) ∨ (a = WrcEv.ix ∧ b = WrcEv.r1) ∨ (a = WrcEv.ix ∧ b = WrcEv.wy) ∨ (a = WrcEv.ix ∧ b = WrcEv.r2) ∨ (a = WrcEv.ix ∧ b = WrcEv.r3) ∨ (a = WrcEv.iy ∧ b = WrcEv.wx) ∨ (a = WrcEv.iy ∧ b = WrcEv.r1) ∨ (a = WrcEv.iy ∧ b = WrcEv.wy) ∨ (a = WrcEv.iy ∧ b = WrcEv.r2) ∨ (a = WrcEv.iy ∧ b = WrcEv.r3) ∨ (a = WrcEv.r1 ∧ b = WrcEv.wy) ∨ (a = WrcEv.r2 ∧ b = WrcEv.r3)

abbrev WrcRf (a b : WrcEv) : Prop := (a = WrcEv.wx ∧ b = WrcEv.r1) ∨ (a = WrcEv.wy ∧ b = WrcEv.r2) ∨ (a = WrcEv.ix ∧ b = WrcEv.r3)

abbrev WrcMo (a b : WrcEv) : Prop := (a = WrcEv.ix ∧ b = WrcEv.wx) ∨ (a = WrcEv.iy ∧ b = WrcEv.wy)

abbrev WrcGraph : Graph WrcEv Bool Nat := ⟨WrcLab, WrcPo, WrcRf, WrcMo⟩

theorem WrcWf : WrcGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    show WrcPo a b → WrcPo b c → WrcPo a c
    cases a <;> cases b <;> cases c <;> simp only [WrcPo, reduceCtorEq, and_true, true_and, or_true, or_false, false_or, and_false, false_and, not_false_eq_true] at * <;> decide
  po_irrefl := by intro a; show ¬ WrcPo a a; cases a <;> simp only [WrcPo, reduceCtorEq, and_true, true_and, or_true, or_false, false_or, and_false, false_and, not_false_eq_true] at * <;> decide
  rf_schreibt := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_liest := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_ort := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_wert := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp only [WrcGraph, WrcLab]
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
  | WrcEv.ix => 0
  | WrcEv.iy => 0
  | WrcEv.wx => 1
  | WrcEv.r1 => 2
  | WrcEv.wy => 2
  | WrcEv.r2 => 3
  | WrcEv.r3 => 3

abbrev WrcWelt : Welt WrcEv := Welt.einfach WrcHart

def WrcRang : WrcEv → Nat
  | WrcEv.ix => 0
  | WrcEv.iy => 0
  | WrcEv.wx => 2
  | WrcEv.r1 => 3
  | WrcEv.wy => 4
  | WrcEv.r2 => 5
  | WrcEv.r3 => 1

theorem WrcRb {r w : WrcEv} (h : Graph.rb WrcGraph r w) : (r = WrcEv.r3 ∧ w = WrcEv.wx) := by
  rcases h with ⟨w', f, m, _⟩
  revert f m; cases w' <;> cases r <;> cases w <;> simp only [WrcGraph, WrcRf, WrcMo] <;> decide

theorem WrcPoLoc {a b : WrcEv} (h : poLoc WrcGraph WrcWelt a b) : (a = WrcEv.ix ∧ b = WrcEv.r1) ∨ (a = WrcEv.ix ∧ b = WrcEv.r3) ∨ (a = WrcEv.iy ∧ b = WrcEv.r2) ∨ (a = WrcEv.iy ∧ b = WrcEv.wy) ∨ (a = WrcEv.ix ∧ b = WrcEv.wx) := by
  rcases h with ⟨p, o⟩
  revert p o; cases a <;> cases b <;> simp only [WrcGraph, WrcPo, WrcLab, Graph.ort, WrcWelt, Welt.einfach, reduceCtorEq, and_true, true_and, or_true, or_false, false_or, and_false, false_and, not_false_eq_true] <;> decide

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


/-- **Write-read causality is allowed** without acquire annotations or dependencies. -/
def WrcErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (W : Welt E), RvwmoKonsistent G W ∧
    ∃ wxV r1V wyV r2V r3V : E,
      G.rf wxV r1V ∧ G.po r1V wyV ∧ G.rf wyV r2V ∧ G.po r2V r3V ∧ G.rb r3V wxV

theorem wrc_erlaubt : WrcErlaubtAussage := by
  refine ⟨WrcEv, Bool, Nat, WrcGraph, WrcWelt, WrcKonsistent, WrcEv.wx, WrcEv.r1, WrcEv.wy, WrcEv.r2, WrcEv.r3, ?_, ?_, ?_, ?_, ?_⟩
  · show WrcRf WrcEv.wx WrcEv.r1; decide
  · show WrcPo WrcEv.r1 WrcEv.wy; decide
  · show WrcRf WrcEv.wy WrcEv.r2; decide
  · show WrcPo WrcEv.r2 WrcEv.r3; decide
  · exact ⟨WrcEv.ix, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inl ⟨rfl, rfl⟩, by decide⟩

end Gabbro.Core.Katalog.Rows.RiscV
