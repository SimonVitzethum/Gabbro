/-
  File:      core/Core/Katalog/Rows/RiscV/Erlaubt2.lean
  Subject:   The remaining allowed outcomes of RVWMO (load buffering, message passing, write-read
             causality, IRIW, coherence and 2+2W), each exhibited as a consistent small execution
             over the shared event structure. The per-event facts are decided by finite case
             analysis; no checker or compiler is run on a source text.
-/
module

public import Core.Katalog.Rows.RiscV.Erlaubt2

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph


/-! ## The Iriw outcome of RVWMO -/

inductive IriwEv where
  | ix | iy | wx | wy | r1x | r1y | r2y | r2x
  deriving DecidableEq, Repr

open IriwEv

instance : Fintype IriwEv where
  elems := {ix, iy, wx, wy, r1x, r1y, r2y, r2x}
  complete := by intro x; cases x <;> simp

abbrev IriwLab : IriwEv → Etikett Bool Nat
  | ix => ⟨.schreiben, false, .rlx, 0, 0⟩
  | iy => ⟨.schreiben, true, .rlx, 0, 0⟩
  | wx => ⟨.schreiben, false, .rlx, 0, 1⟩
  | wy => ⟨.schreiben, true, .rlx, 0, 1⟩
  | r1x => ⟨.lesen, false, .rlx, 1, 0⟩
  | r1y => ⟨.lesen, true, .rlx, 0, 0⟩
  | r2y => ⟨.lesen, true, .rlx, 1, 0⟩
  | r2x => ⟨.lesen, false, .rlx, 0, 0⟩

abbrev IriwPo (a b : IriwEv) : Prop := (a = ix ∧ b = iy) ∨ (a = ix ∧ b = wx) ∨ (a = ix ∧ b = wy) ∨ (a = ix ∧ b = r1x) ∨ (a = ix ∧ b = r1y) ∨ (a = ix ∧ b = r2y) ∨ (a = ix ∧ b = r2x) ∨ (a = iy ∧ b = wx) ∨ (a = iy ∧ b = wy) ∨ (a = iy ∧ b = r1x) ∨ (a = iy ∧ b = r1y) ∨ (a = iy ∧ b = r2y) ∨ (a = iy ∧ b = r2x) ∨ (a = wx ∧ b = r1x) ∨ (a = wx ∧ b = r1y) ∨ (a = r1x ∧ b = r1y) ∨ (a = wy ∧ b = r2y) ∨ (a = wy ∧ b = r2x) ∨ (a = r2y ∧ b = r2x)

abbrev IriwRf (a b : IriwEv) : Prop := (a = wx ∧ b = r1x) ∨ (a = iy ∧ b = r1y) ∨ (a = wy ∧ b = r2y) ∨ (a = ix ∧ b = r2x)

abbrev IriwMo (a b : IriwEv) : Prop := (a = ix ∧ b = wx) ∨ (a = iy ∧ b = wy)

abbrev IriwGraph : Graph IriwEv Bool Nat := ⟨IriwLab, IriwPo, IriwRf, IriwMo⟩

theorem IriwWf : IriwGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    show IriwPo a b → IriwPo b c → IriwPo a c
    cases a <;> cases b <;> cases c <;> simp only [IriwPo, reduceCtorEq, and_true, true_and, or_true, or_false, false_or, and_false, false_and, not_false_eq_true] at * <;> decide
  po_irrefl := by intro a; show ¬ IriwPo a a; cases a <;> simp only [IriwPo, reduceCtorEq, and_true, true_and, or_true, or_false, false_or, and_false, false_and, not_false_eq_true] at * <;> decide
  rf_schreibt := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_liest := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_ort := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_wert := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_eindeutig := by
    rintro w w' r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      first | exact h1.symm | exact absurd h2 (by decide)
  mo_schreibt := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨trivial, trivial⟩
  mo_ort := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  mo_trans := by
    intro a b c
    show IriwMo a b → IriwMo b c → IriwMo a c
    cases a <;> cases b <;> cases c <;> decide
  mo_irrefl := by intro a; show ¬ IriwMo a a; cases a <;> decide
  mo_total := by
    intro a b ha hb ho hne
    show IriwMo a b ∨ IriwMo b a
    cases a <;> cases b <;>
      first
        | decide
        | exact False.elim ha
        | exact False.elim hb
        | exact absurd rfl hne
        | (simp only [Graph.ort, IriwGraph, IriwLab, Bool.false_eq_true, Bool.true_eq_false] at ho; done)
  rmw_nicht_na := by
    intro a h
    cases a <;> simp only [Graph.istRmw, IriwGraph, IriwLab, reduceCtorEq] at h

def IriwHart : IriwEv → Nat
  | ix => 0
  | iy => 0
  | wx => 1
  | wy => 2
  | r1x => 1
  | r1y => 1
  | r2y => 2
  | r2x => 2

abbrev IriwWelt : Welt IriwEv := Welt.einfach IriwHart

def IriwRang : IriwEv → Nat
  | ix => 0
  | iy => 0
  | wx => 2
  | wy => 2
  | r1x => 3
  | r1y => 1
  | r2y => 3
  | r2x => 1

theorem IriwRb {r w : IriwEv} (h : Graph.rb IriwGraph r w) : (r = r1y ∧ w = wy) ∨ (r = r2x ∧ w = wx) := by
  rcases h with ⟨w', f, m, _⟩
  revert f m; cases w' <;> cases r <;> cases w <;> simp only [IriwGraph, IriwRf, IriwMo] <;> decide

theorem IriwPoLoc {a b : IriwEv} (h : poLoc IriwGraph IriwWelt a b) : (a = iy ∧ b = r2y) ∨ (a = wy ∧ b = r2y) ∨ (a = ix ∧ b = r1x) ∨ (a = wx ∧ b = r1x) ∨ (a = iy ∧ b = r1y) ∨ (a = iy ∧ b = wy) ∨ (a = ix ∧ b = wx) ∨ (a = ix ∧ b = r2x) := by
  rcases h with ⟨p, o⟩
  revert p o; cases a <;> cases b <;> simp only [IriwGraph, IriwPo, IriwLab, Graph.ort, IriwWelt, Welt.einfach] <;> decide

theorem IriwPpo {a b : IriwEv} (h : ppo IriwGraph IriwWelt a b) : poLoc IriwGraph IriwWelt a b :=
  ppoNurPoLoc IriwGraph IriwWelt (by intro e; cases e <;> decide) (by intro e; cases e <;> decide)
    (by intro e f hd; exact hd) (by intro e f hd; exact hd)
    (by intro e f hd; exact hd) (by intro e f hd; exact hd)
    (by intro e hr; cases e <;> simp only [IriwGraph, IriwLab, Graph.istRmw, reduceCtorEq] at hr) h

theorem IriwKonsistent : RvwmoKonsistent IriwGraph IriwWelt := by
  apply konsistentVonRang IriwGraph IriwWelt IriwRang IriwWf
  · intro a b h
    rcases h with hmo | hrf | hrb | hpo
    · rcases hmo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases IriwRb hrb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases IriwPoLoc hpo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro a b h
    rcases h with hmo | hrfe | hrb | hppo
    · rcases hmo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases hrfe with ⟨hrf, _⟩
      rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases IriwRb hrb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases IriwPpo hppo with hpol
      rcases IriwPoLoc hpol with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro r w x hp
    exact False.elim hp

/-! ## The Co outcome of RVWMO -/

inductive CoEv where
  | w0 | w1 | r1 | r2
  deriving DecidableEq, Repr

open CoEv

instance : Fintype CoEv where
  elems := {w0, w1, r1, r2}
  complete := by intro x; cases x <;> simp

abbrev CoLab : CoEv → Etikett Bool Nat
  | w0 => ⟨.schreiben, false, .rlx, 0, 0⟩
  | w1 => ⟨.schreiben, false, .rlx, 0, 1⟩
  | r1 => ⟨.lesen, false, .rlx, 0, 1⟩
  | r2 => ⟨.lesen, false, .rlx, 0, 1⟩

abbrev CoPo (a b : CoEv) : Prop := (a = w0 ∧ b = w1) ∨ (a = w0 ∧ b = r1) ∨ (a = w0 ∧ b = r2) ∨ (a = w1 ∧ b = r1) ∨ (a = w1 ∧ b = r2) ∨ (a = r1 ∧ b = r2)

abbrev CoRf (a b : CoEv) : Prop := (a = w1 ∧ b = r1) ∨ (a = w1 ∧ b = r2)

abbrev CoMo (a b : CoEv) : Prop := (a = w0 ∧ b = w1)

abbrev CoGraph : Graph CoEv Bool Nat := ⟨CoLab, CoPo, CoRf, CoMo⟩

theorem CoWf : CoGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    show CoPo a b → CoPo b c → CoPo a c
    cases a <;> cases b <;> cases c <;> decide
  po_irrefl := by intro a; show ¬ CoPo a a; cases a <;> decide
  rf_schreibt := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_liest := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_ort := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_wert := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_eindeutig := by
    rintro w w' r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      first | exact h1.symm | exact absurd h2 (by decide)
  mo_schreibt := by rintro a b (⟨rfl, rfl⟩) <;> exact ⟨trivial, trivial⟩
  mo_ort := by rintro a b (⟨rfl, rfl⟩) <;> rfl
  mo_trans := by
    intro a b c
    show CoMo a b → CoMo b c → CoMo a c
    cases a <;> cases b <;> cases c <;> decide
  mo_irrefl := by intro a; show ¬ CoMo a a; cases a <;> decide
  mo_total := by
    intro a b ha hb ho hne
    show CoMo a b ∨ CoMo b a
    cases a <;> cases b <;>
      first
        | decide
        | exact False.elim ha
        | exact False.elim hb
        | exact absurd rfl hne
        | (simp only [Graph.ort, CoGraph, CoLab, Bool.false_eq_true, Bool.true_eq_false] at ho; done)
  rmw_nicht_na := by
    intro a h
    cases a <;> simp only [Graph.istRmw, CoGraph, CoLab, reduceCtorEq] at h

def CoHart : CoEv → Nat
  | w0 => 0
  | w1 => 1
  | r1 => 1
  | r2 => 1

abbrev CoWelt : Welt CoEv := Welt.einfach CoHart

def CoRang : CoEv → Nat
  | w0 => 0
  | w1 => 1
  | r1 => 2
  | r2 => 3

theorem CoRb {r w : CoEv} (h : Graph.rb CoGraph r w) : False := by
  rcases h with ⟨w', f, m, _⟩
  cases w' <;> cases r <;> cases w <;> simp only [CoGraph, CoRf, CoMo] at f m

theorem CoPoLoc {a b : CoEv} (h : poLoc CoGraph CoWelt a b) : (a = w0 ∧ b = r1) ∨ (a = w0 ∧ b = r2) ∨ (a = w1 ∧ b = r1) ∨ (a = r1 ∧ b = r2) ∨ (a = w0 ∧ b = w1) ∨ (a = w1 ∧ b = r2) := by
  rcases h with ⟨p, o⟩
  revert p o; cases a <;> cases b <;> simp only [CoGraph, CoPo, CoLab, Graph.ort, CoWelt, Welt.einfach] <;> decide

theorem CoPpo {a b : CoEv} (h : ppo CoGraph CoWelt a b) : poLoc CoGraph CoWelt a b :=
  ppoNurPoLoc CoGraph CoWelt (by intro e; cases e <;> decide) (by intro e; cases e <;> decide)
    (by intro e f hd; exact hd) (by intro e f hd; exact hd)
    (by intro e f hd; exact hd) (by intro e f hd; exact hd)
    (by intro e hr; cases e <;> simp only [CoGraph, CoLab, Graph.istRmw, reduceCtorEq] at hr) h

theorem CoKonsistent : RvwmoKonsistent CoGraph CoWelt := by
  apply konsistentVonRang CoGraph CoWelt CoRang CoWf
  · intro a b h
    rcases h with hmo | hrf | hrb | hpo
    · rcases hmo with ⟨rfl, rfl⟩ <;> decide
    · rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · exact False.elim (CoRb hrb)
    · rcases CoPoLoc hpo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro a b h
    rcases h with hmo | hrfe | hrb | hppo
    · rcases hmo with ⟨rfl, rfl⟩ <;> decide
    · rcases hrfe with ⟨hrf, _⟩
      rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · exact False.elim (CoRb hrb)
    · rcases CoPpo hppo with hpol
      rcases CoPoLoc hpol with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro r w x hp
    exact False.elim hp

/-! ## The Zp2w outcome of RVWMO -/

inductive Zp2wEv where
  | ix | iy | wx1 | wy2 | ry | wy1 | wx2 | rx
  deriving DecidableEq, Repr

open Zp2wEv

instance : Fintype Zp2wEv where
  elems := {ix, iy, wx1, wy2, ry, wy1, wx2, rx}
  complete := by intro x; cases x <;> simp

abbrev Zp2wLab : Zp2wEv → Etikett Bool Nat
  | ix => ⟨.schreiben, false, .rlx, 0, 0⟩
  | iy => ⟨.schreiben, true, .rlx, 0, 0⟩
  | wx1 => ⟨.schreiben, false, .rlx, 0, 1⟩
  | wy2 => ⟨.schreiben, true, .rlx, 0, 2⟩
  | ry => ⟨.lesen, true, .rlx, 2, 0⟩
  | wy1 => ⟨.schreiben, true, .rlx, 0, 1⟩
  | wx2 => ⟨.schreiben, false, .rlx, 0, 2⟩
  | rx => ⟨.lesen, false, .rlx, 2, 0⟩

abbrev Zp2wPo (a b : Zp2wEv) : Prop := (a = ix ∧ b = iy) ∨ (a = ix ∧ b = wx1) ∨ (a = ix ∧ b = wy2) ∨ (a = ix ∧ b = ry) ∨ (a = ix ∧ b = wy1) ∨ (a = ix ∧ b = wx2) ∨ (a = ix ∧ b = rx) ∨ (a = iy ∧ b = wx1) ∨ (a = iy ∧ b = wy2) ∨ (a = iy ∧ b = ry) ∨ (a = iy ∧ b = wy1) ∨ (a = iy ∧ b = wx2) ∨ (a = iy ∧ b = rx) ∨ (a = wx1 ∧ b = wy2) ∨ (a = wx1 ∧ b = ry) ∨ (a = wy2 ∧ b = ry) ∨ (a = wy1 ∧ b = wx2) ∨ (a = wy1 ∧ b = rx) ∨ (a = wx2 ∧ b = rx)

abbrev Zp2wRf (a b : Zp2wEv) : Prop := (a = wy2 ∧ b = ry) ∨ (a = wx2 ∧ b = rx)

abbrev Zp2wMo (a b : Zp2wEv) : Prop := (a = ix ∧ b = wx1) ∨ (a = wx1 ∧ b = wx2) ∨ (a = iy ∧ b = wy1) ∨ (a = wy1 ∧ b = wy2)

abbrev Zp2wGraph : Graph Zp2wEv Bool Nat := ⟨Zp2wLab, Zp2wPo, Zp2wRf, Zp2wMo⟩

theorem Zp2wWf : Zp2wGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    show Zp2wPo a b → Zp2wPo b c → Zp2wPo a c
    cases a <;> cases b <;> cases c <;> decide
  po_irrefl := by intro a; show ¬ Zp2wPo a a; cases a <;> decide
  rf_schreibt := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_liest := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_ort := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_wert := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_eindeutig := by
    rintro w w' r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      first | exact h1.symm | exact absurd h2 (by decide)
  mo_schreibt := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨trivial, trivial⟩
  mo_ort := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  mo_trans := by
    intro a b c
    show Zp2wMo a b → Zp2wMo b c → Zp2wMo a c
    cases a <;> cases b <;> cases c <;> decide
  mo_irrefl := by intro a; show ¬ Zp2wMo a a; cases a <;> decide
  mo_total := by
    intro a b ha hb ho hne
    show Zp2wMo a b ∨ Zp2wMo b a
    cases a <;> cases b <;>
      first
        | decide
        | exact False.elim ha
        | exact False.elim hb
        | exact absurd rfl hne
        | (simp only [Graph.ort, Zp2wGraph, Zp2wLab, Bool.false_eq_true, Bool.true_eq_false] at ho; done)
  rmw_nicht_na := by
    intro a h
    cases a <;> simp only [Graph.istRmw, Zp2wGraph, Zp2wLab, reduceCtorEq] at h

def Zp2wHart : Zp2wEv → Nat
  | ix => 0
  | iy => 0
  | wx1 => 1
  | wy2 => 1
  | ry => 1
  | wy1 => 2
  | wx2 => 2
  | rx => 2

abbrev Zp2wWelt : Welt Zp2wEv := Welt.einfach Zp2wHart

def Zp2wRang : Zp2wEv → Nat
  | ix => 0
  | iy => 0
  | wx1 => 1
  | wy2 => 2
  | ry => 3
  | wy1 => 1
  | wx2 => 2
  | rx => 3

theorem Zp2wRb {r w : Zp2wEv} (h : Graph.rb Zp2wGraph r w) : False := by
  rcases h with ⟨w', f, m, _⟩
  cases w' <;> cases r <;> cases w <;> simp only [Zp2wGraph, Zp2wRf, Zp2wMo] at f m

theorem Zp2wPoLoc {a b : Zp2wEv} (h : poLoc Zp2wGraph Zp2wWelt a b) : (a = ix ∧ b = wx1) ∨ (a = iy ∧ b = wy2) ∨ (a = wx2 ∧ b = rx) ∨ (a = iy ∧ b = ry) ∨ (a = ix ∧ b = wx2) ∨ (a = ix ∧ b = rx) ∨ (a = iy ∧ b = wy1) ∨ (a = wy2 ∧ b = ry) := by
  rcases h with ⟨p, o⟩
  revert p o; cases a <;> cases b <;> simp only [Zp2wGraph, Zp2wPo, Zp2wLab, Graph.ort, Zp2wWelt, Welt.einfach] <;> decide

theorem Zp2wPpo {a b : Zp2wEv} (h : ppo Zp2wGraph Zp2wWelt a b) : poLoc Zp2wGraph Zp2wWelt a b :=
  ppoNurPoLoc Zp2wGraph Zp2wWelt (by intro e; cases e <;> decide) (by intro e; cases e <;> decide)
    (by intro e f hd; exact hd) (by intro e f hd; exact hd)
    (by intro e f hd; exact hd) (by intro e f hd; exact hd)
    (by intro e hr; cases e <;> simp only [Zp2wGraph, Zp2wLab, Graph.istRmw, reduceCtorEq] at hr) h

theorem Zp2wKonsistent : RvwmoKonsistent Zp2wGraph Zp2wWelt := by
  apply konsistentVonRang Zp2wGraph Zp2wWelt Zp2wRang Zp2wWf
  · intro a b h
    rcases h with hmo | hrf | hrb | hpo
    · rcases hmo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · exact False.elim (Zp2wRb hrb)
    · rcases Zp2wPoLoc hpo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro a b h
    rcases h with hmo | hrfe | hrb | hppo
    · rcases hmo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases hrfe with ⟨hrf, _⟩
      rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · exact False.elim (Zp2wRb hrb)
    · rcases Zp2wPpo hppo with hpol
      rcases Zp2wPoLoc hpol with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro r w x hp
    exact False.elim hp


/-- **IRIW is allowed:** two readers disagree on the order of two independent writes. -/
def IriwErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (W : Welt E), RvwmoKonsistent G W ∧
    ∃ wx wy r1x r1y r2y r2x : E,
      G.rf wx r1x ∧ G.po r1x r1y ∧ G.rb r1y wy ∧
      G.rf wy r2y ∧ G.po r2y r2x ∧ G.rb r2x wx

theorem iriw_erlaubt : IriwErlaubtAussage := by
  refine ⟨IriwEv, Bool, Nat, IriwGraph, IriwWelt, IriwKonsistent, wx, wy, r1x, r1y, r2y, r2x,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show IriwRf wx r1x; decide
  · show IriwPo r1x r1y; decide
  · exact ⟨iy, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, by decide⟩
  · show IriwRf wy r2y; decide
  · show IriwPo r2y r2x; decide
  · exact ⟨ix, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, by decide⟩

/-- **Coherence in the allowed direction:** later writes and reads take later writes. -/
def CoRRErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (W : Welt E), RvwmoKonsistent G W ∧
    ∃ r₁ r₂ w : E, poLoc G W r₁ r₂ ∧ G.rf w r₁ ∧ G.rf w r₂

def CoWWErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (W : Welt E), RvwmoKonsistent G W ∧
    ∃ w₀ w₁ : E, poLoc G W w₀ w₁ ∧ G.mo w₀ w₁

theorem co_erlaubt : CoRRErlaubtAussage ∧ CoWWErlaubtAussage := by
  constructor
  · refine ⟨CoEv, Bool, Nat, CoGraph, CoWelt, CoKonsistent, r1, r2, w1, ?_, ?_, ?_⟩
    · exact ⟨show CoPo r1 r2 by decide, rfl⟩
    · show CoRf w1 r1; decide
    · show CoRf w1 r2; decide
  · refine ⟨CoEv, Bool, Nat, CoGraph, CoWelt, CoKonsistent, w0, w1, ?_, ?_⟩
    · exact ⟨show CoPo w0 w1 by decide, rfl⟩
    · show CoMo w0 w1; decide

/-- **2+2W in the allowed direction:** both threads see their own later store. -/
def ZweiPlusZweiWErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (W : Welt E), RvwmoKonsistent G W ∧
    ∃ wx₁ wy₂ ry wy₁ wx₂ rx : E,
      G.po wx₁ wy₂ ∧ G.po wy₂ ry ∧ G.po wy₁ wx₂ ∧ G.po wx₂ rx ∧
      G.rf wy₂ ry ∧ G.rf wx₂ rx ∧ G.mo wx₁ wx₂ ∧ G.mo wy₁ wy₂

theorem zwei_plus_zwei_w_erlaubt : ZweiPlusZweiWErlaubtAussage := by
  refine ⟨Zp2wEv, Bool, Nat, Zp2wGraph, Zp2wWelt, Zp2wKonsistent, wx1, wy2, ry, wy1, wx2, rx,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Zp2wPo wx1 wy2; decide
  · show Zp2wPo wy2 ry; decide
  · show Zp2wPo wy1 wx2; decide
  · show Zp2wPo wx2 rx; decide
  · show Zp2wRf wy2 ry; decide
  · show Zp2wRf wx2 rx; decide
  · show Zp2wMo wx1 wx2; decide
  · show Zp2wMo wy1 wy2; decide

end Gabbro.Core.Katalog.Rows.RiscV
