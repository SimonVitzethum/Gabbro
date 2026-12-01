/-
  File:      core/Core/Target/RiscV/Modell/Erlaubt3.lean
  Subject:   The remaining allowed outcomes of RVWMO (load buffering, message passing, write-read
             causality, IRIW, coherence and 2+2W), each exhibited as a consistent small execution
             over the shared event structure. The per-event facts are decided by finite case
             analysis; no checker or compiler is run on a source text.
-/
module

public import Core.Target.RiscV.Modell.Erlaubt2

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph


/-! ## The Iriw outcome of RVWMO -/

inductive IriwEv where
  | ix | iy | wx | wy | r1x | r1y | r2y | r2x
  deriving DecidableEq, Repr


instance : Fintype IriwEv where
  elems := {IriwEv.ix, IriwEv.iy, IriwEv.wx, IriwEv.wy, IriwEv.r1x, IriwEv.r1y, IriwEv.r2y, IriwEv.r2x}
  complete := by intro x; cases x <;> simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_true, true_or, false_or]

abbrev IriwLab : IriwEv → Etikett Bool Nat
  | IriwEv.ix => ⟨.schreiben, false, .rlx, 0, 0⟩
  | IriwEv.iy => ⟨.schreiben, true, .rlx, 0, 0⟩
  | IriwEv.wx => ⟨.schreiben, false, .rlx, 0, 1⟩
  | IriwEv.wy => ⟨.schreiben, true, .rlx, 0, 1⟩
  | IriwEv.r1x => ⟨.lesen, false, .rlx, 1, 0⟩
  | IriwEv.r1y => ⟨.lesen, true, .rlx, 0, 0⟩
  | IriwEv.r2y => ⟨.lesen, true, .rlx, 1, 0⟩
  | IriwEv.r2x => ⟨.lesen, false, .rlx, 0, 0⟩

abbrev IriwPo (a b : IriwEv) : Prop := (a = IriwEv.ix ∧ b = IriwEv.iy) ∨ (a = IriwEv.ix ∧ b = IriwEv.wx) ∨ (a = IriwEv.ix ∧ b = IriwEv.wy) ∨ (a = IriwEv.ix ∧ b = IriwEv.r1x) ∨ (a = IriwEv.ix ∧ b = IriwEv.r1y) ∨ (a = IriwEv.ix ∧ b = IriwEv.r2y) ∨ (a = IriwEv.ix ∧ b = IriwEv.r2x) ∨ (a = IriwEv.iy ∧ b = IriwEv.wx) ∨ (a = IriwEv.iy ∧ b = IriwEv.wy) ∨ (a = IriwEv.iy ∧ b = IriwEv.r1x) ∨ (a = IriwEv.iy ∧ b = IriwEv.r1y) ∨ (a = IriwEv.iy ∧ b = IriwEv.r2y) ∨ (a = IriwEv.iy ∧ b = IriwEv.r2x) ∨ (a = IriwEv.wx ∧ b = IriwEv.r1x) ∨ (a = IriwEv.wx ∧ b = IriwEv.r1y) ∨ (a = IriwEv.r1x ∧ b = IriwEv.r1y) ∨ (a = IriwEv.wy ∧ b = IriwEv.r2y) ∨ (a = IriwEv.wy ∧ b = IriwEv.r2x) ∨ (a = IriwEv.r2y ∧ b = IriwEv.r2x)

abbrev IriwRf (a b : IriwEv) : Prop := (a = IriwEv.wx ∧ b = IriwEv.r1x) ∨ (a = IriwEv.iy ∧ b = IriwEv.r1y) ∨ (a = IriwEv.wy ∧ b = IriwEv.r2y) ∨ (a = IriwEv.ix ∧ b = IriwEv.r2x)

abbrev IriwMo (a b : IriwEv) : Prop := (a = IriwEv.ix ∧ b = IriwEv.wx) ∨ (a = IriwEv.iy ∧ b = IriwEv.wy)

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
  rf_wert := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp only [IriwGraph, IriwLab]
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
  | IriwEv.ix => 0
  | IriwEv.iy => 0
  | IriwEv.wx => 1
  | IriwEv.wy => 2
  | IriwEv.r1x => 1
  | IriwEv.r1y => 1
  | IriwEv.r2y => 2
  | IriwEv.r2x => 2

abbrev IriwWelt : Welt IriwEv := Welt.einfach IriwHart

def IriwRang : IriwEv → Nat
  | IriwEv.ix => 0
  | IriwEv.iy => 0
  | IriwEv.wx => 2
  | IriwEv.wy => 2
  | IriwEv.r1x => 3
  | IriwEv.r1y => 1
  | IriwEv.r2y => 3
  | IriwEv.r2x => 1

theorem IriwRb {r w : IriwEv} (h : Graph.rb IriwGraph r w) : (r = IriwEv.r2x ∧ w = IriwEv.wx) ∨ (r = IriwEv.r1y ∧ w = IriwEv.wy) := by
  rcases h with ⟨w', f, m, _⟩
  revert f m; cases w' <;> cases r <;> cases w <;> simp only [IriwGraph, IriwRf, IriwMo] <;> decide

theorem IriwPoLoc {a b : IriwEv} (h : poLoc IriwGraph IriwWelt a b) : (a = IriwEv.wy ∧ b = IriwEv.r2y) ∨ (a = IriwEv.ix ∧ b = IriwEv.r2x) ∨ (a = IriwEv.iy ∧ b = IriwEv.wy) ∨ (a = IriwEv.wx ∧ b = IriwEv.r1x) ∨ (a = IriwEv.iy ∧ b = IriwEv.r2y) ∨ (a = IriwEv.ix ∧ b = IriwEv.wx) ∨ (a = IriwEv.ix ∧ b = IriwEv.r1x) ∨ (a = IriwEv.iy ∧ b = IriwEv.r1y) := by
  rcases h with ⟨p, o⟩
  revert p o; cases a <;> cases b <;> simp only [IriwGraph, IriwPo, IriwLab, Graph.ort, IriwWelt, Welt.einfach, reduceCtorEq, and_true, true_and, or_true, or_false, false_or, and_false, false_and, not_false_eq_true] <;> decide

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


/-- **IRIW is allowed:** two readers disagree on the order of two independent writes. -/
def IriwErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (W : Welt E), RvwmoKonsistent G W ∧
    ∃ wxV wyV r1xV r1yV r2yV r2xV : E,
      G.rf wxV r1xV ∧ G.po r1xV r1yV ∧ G.rb r1yV wyV ∧
      G.rf wyV r2yV ∧ G.po r2yV r2xV ∧ G.rb r2xV wxV

theorem iriw_erlaubt : IriwErlaubtAussage := by
  refine ⟨IriwEv, Bool, Nat, IriwGraph, IriwWelt, IriwKonsistent, IriwEv.wx, IriwEv.wy, IriwEv.r1x, IriwEv.r1y, IriwEv.r2y, IriwEv.r2x,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show IriwRf IriwEv.wx IriwEv.r1x; decide
  · show IriwPo IriwEv.r1x IriwEv.r1y; decide
  · exact ⟨IriwEv.iy, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr ⟨rfl, rfl⟩, by decide⟩
  · show IriwRf IriwEv.wy IriwEv.r2y; decide
  · show IriwPo IriwEv.r2y IriwEv.r2x; decide
  · exact ⟨IriwEv.ix, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), Or.inl ⟨rfl, rfl⟩, by decide⟩

/-! ## The Co outcome of RVWMO -/

inductive CoEv where
  | w0 | w1 | r1 | r2
  deriving DecidableEq, Repr


instance : Fintype CoEv where
  elems := {CoEv.w0, CoEv.w1, CoEv.r1, CoEv.r2}
  complete := by intro x; cases x <;> simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_true, true_or, false_or]

abbrev CoLab : CoEv → Etikett Bool Nat
  | CoEv.w0 => ⟨.schreiben, false, .rlx, 0, 0⟩
  | CoEv.w1 => ⟨.schreiben, false, .rlx, 0, 1⟩
  | CoEv.r1 => ⟨.lesen, false, .rlx, 1, 0⟩
  | CoEv.r2 => ⟨.lesen, false, .rlx, 1, 0⟩

abbrev CoPo (a b : CoEv) : Prop := (a = CoEv.w0 ∧ b = CoEv.w1) ∨ (a = CoEv.w0 ∧ b = CoEv.r1) ∨ (a = CoEv.w0 ∧ b = CoEv.r2) ∨ (a = CoEv.w1 ∧ b = CoEv.r1) ∨ (a = CoEv.w1 ∧ b = CoEv.r2) ∨ (a = CoEv.r1 ∧ b = CoEv.r2)

abbrev CoRf (a b : CoEv) : Prop := (a = CoEv.w1 ∧ b = CoEv.r1) ∨ (a = CoEv.w1 ∧ b = CoEv.r2)

abbrev CoMo (a b : CoEv) : Prop := (a = CoEv.w0 ∧ b = CoEv.w1)

abbrev CoGraph : Graph CoEv Bool Nat := ⟨CoLab, CoPo, CoRf, CoMo⟩

theorem CoWf : CoGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    show CoPo a b → CoPo b c → CoPo a c
    cases a <;> cases b <;> cases c <;> simp only [CoPo, reduceCtorEq, and_true, true_and, or_true, or_false, false_or, and_false, false_and, not_false_eq_true] at * <;> decide
  po_irrefl := by intro a; show ¬ CoPo a a; cases a <;> simp only [CoPo, reduceCtorEq, and_true, true_and, or_true, or_false, false_or, and_false, false_and, not_false_eq_true] at * <;> decide
  rf_schreibt := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_liest := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_ort := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_wert := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp only [CoGraph, CoLab]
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
  | CoEv.w0 => 0
  | CoEv.w1 => 1
  | CoEv.r1 => 1
  | CoEv.r2 => 1

abbrev CoWelt : Welt CoEv := Welt.einfach CoHart

def CoRang : CoEv → Nat
  | CoEv.w0 => 0
  | CoEv.w1 => 1
  | CoEv.r1 => 2
  | CoEv.r2 => 3

theorem CoRb {r w : CoEv} (h : Graph.rb CoGraph r w) : False := by
  rcases h with ⟨w', f, m, _⟩
  cases w' <;> cases r <;> cases w <;> simp only [CoGraph, CoRf, CoMo, reduceCtorEq, and_true, true_and, or_true, or_false, false_or, and_false, false_and, not_false_eq_true] at f m ⊢

theorem CoPoLoc {a b : CoEv} (h : poLoc CoGraph CoWelt a b) : (a = CoEv.w0 ∧ b = CoEv.w1) ∨ (a = CoEv.w1 ∧ b = CoEv.r2) ∨ (a = CoEv.w1 ∧ b = CoEv.r1) ∨ (a = CoEv.w0 ∧ b = CoEv.r1) ∨ (a = CoEv.w0 ∧ b = CoEv.r2) ∨ (a = CoEv.r1 ∧ b = CoEv.r2) := by
  rcases h with ⟨p, o⟩
  revert p o; cases a <;> cases b <;> simp only [CoGraph, CoPo, CoLab, Graph.ort, CoWelt, Welt.einfach, reduceCtorEq, and_true, true_and, or_true, or_false, false_or, and_false, false_and, not_false_eq_true] <;> decide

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


/-- **Coherence in the allowed direction:** later writes and reads take later writes. -/
def CoRRErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (W : Welt E), RvwmoKonsistent G W ∧
    ∃ r₁V r₂V wV : E, poLoc G W r₁V r₂V ∧ G.rf wV r₁V ∧ G.rf wV r₂V

def CoWWErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (W : Welt E), RvwmoKonsistent G W ∧
    ∃ w₀V w₁V : E, poLoc G W w₀V w₁V ∧ G.mo w₀V w₁V

theorem co_erlaubt : CoRRErlaubtAussage ∧ CoWWErlaubtAussage := by
  constructor
  · refine ⟨CoEv, Bool, Nat, CoGraph, CoWelt, CoKonsistent, CoEv.r1, CoEv.r2, CoEv.w1, ?_, ?_, ?_⟩
    · exact ⟨show CoPo CoEv.r1 CoEv.r2 by decide, rfl⟩
    · show CoRf CoEv.w1 CoEv.r1; decide
    · show CoRf CoEv.w1 CoEv.r2; decide
  · refine ⟨CoEv, Bool, Nat, CoGraph, CoWelt, CoKonsistent, CoEv.w0, CoEv.w1, ?_, ?_⟩
    · exact ⟨show CoPo CoEv.w0 CoEv.w1 by decide, rfl⟩
    · show CoMo CoEv.w0 CoEv.w1; decide

/-! ## The Zp2w outcome of RVWMO -/

inductive Zp2wEv where
  | ix | iy | wx1 | wy2 | ry | wy1 | wx2 | rx
  deriving DecidableEq, Repr


instance : Fintype Zp2wEv where
  elems := {Zp2wEv.ix, Zp2wEv.iy, Zp2wEv.wx1, Zp2wEv.wy2, Zp2wEv.ry, Zp2wEv.wy1, Zp2wEv.wx2, Zp2wEv.rx}
  complete := by intro x; cases x <;> simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_true, true_or, false_or]

abbrev Zp2wLab : Zp2wEv → Etikett Bool Nat
  | Zp2wEv.ix => ⟨.schreiben, false, .rlx, 0, 0⟩
  | Zp2wEv.iy => ⟨.schreiben, true, .rlx, 0, 0⟩
  | Zp2wEv.wx1 => ⟨.schreiben, false, .rlx, 0, 1⟩
  | Zp2wEv.wy2 => ⟨.schreiben, true, .rlx, 0, 2⟩
  | Zp2wEv.ry => ⟨.lesen, true, .rlx, 2, 0⟩
  | Zp2wEv.wy1 => ⟨.schreiben, true, .rlx, 0, 1⟩
  | Zp2wEv.wx2 => ⟨.schreiben, false, .rlx, 0, 2⟩
  | Zp2wEv.rx => ⟨.lesen, false, .rlx, 2, 0⟩

abbrev Zp2wPo (a b : Zp2wEv) : Prop := (a = Zp2wEv.ix ∧ b = Zp2wEv.iy) ∨ (a = Zp2wEv.ix ∧ b = Zp2wEv.wx1) ∨ (a = Zp2wEv.ix ∧ b = Zp2wEv.wy2) ∨ (a = Zp2wEv.ix ∧ b = Zp2wEv.ry) ∨ (a = Zp2wEv.ix ∧ b = Zp2wEv.wy1) ∨ (a = Zp2wEv.ix ∧ b = Zp2wEv.wx2) ∨ (a = Zp2wEv.ix ∧ b = Zp2wEv.rx) ∨ (a = Zp2wEv.iy ∧ b = Zp2wEv.wx1) ∨ (a = Zp2wEv.iy ∧ b = Zp2wEv.wy2) ∨ (a = Zp2wEv.iy ∧ b = Zp2wEv.ry) ∨ (a = Zp2wEv.iy ∧ b = Zp2wEv.wy1) ∨ (a = Zp2wEv.iy ∧ b = Zp2wEv.wx2) ∨ (a = Zp2wEv.iy ∧ b = Zp2wEv.rx) ∨ (a = Zp2wEv.wx1 ∧ b = Zp2wEv.wy2) ∨ (a = Zp2wEv.wx1 ∧ b = Zp2wEv.ry) ∨ (a = Zp2wEv.wy2 ∧ b = Zp2wEv.ry) ∨ (a = Zp2wEv.wy1 ∧ b = Zp2wEv.wx2) ∨ (a = Zp2wEv.wy1 ∧ b = Zp2wEv.rx) ∨ (a = Zp2wEv.wx2 ∧ b = Zp2wEv.rx)

abbrev Zp2wRf (a b : Zp2wEv) : Prop := (a = Zp2wEv.wy2 ∧ b = Zp2wEv.ry) ∨ (a = Zp2wEv.wx2 ∧ b = Zp2wEv.rx)

abbrev Zp2wMo (a b : Zp2wEv) : Prop := (a = Zp2wEv.ix ∧ b = Zp2wEv.wx1) ∨ (a = Zp2wEv.wx1 ∧ b = Zp2wEv.wx2) ∨ (a = Zp2wEv.ix ∧ b = Zp2wEv.wx2) ∨ (a = Zp2wEv.iy ∧ b = Zp2wEv.wy1) ∨ (a = Zp2wEv.wy1 ∧ b = Zp2wEv.wy2) ∨ (a = Zp2wEv.iy ∧ b = Zp2wEv.wy2)

abbrev Zp2wGraph : Graph Zp2wEv Bool Nat := ⟨Zp2wLab, Zp2wPo, Zp2wRf, Zp2wMo⟩

theorem Zp2wWf : Zp2wGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    show Zp2wPo a b → Zp2wPo b c → Zp2wPo a c
    cases a <;> cases b <;> cases c <;> simp only [Zp2wPo, reduceCtorEq, and_true, true_and, or_true, or_false, false_or, and_false, false_and, not_false_eq_true] at * <;> decide
  po_irrefl := by intro a; show ¬ Zp2wPo a a; cases a <;> simp only [Zp2wPo, reduceCtorEq, and_true, true_and, or_true, or_false, false_or, and_false, false_and, not_false_eq_true] at * <;> decide
  rf_schreibt := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_liest := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_ort := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_wert := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp only [Zp2wGraph, Zp2wLab]
  rf_eindeutig := by
    rintro w w' r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      first | exact h1.symm | exact absurd h2 (by decide)
  mo_schreibt := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨trivial, trivial⟩
  mo_ort := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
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
  | Zp2wEv.ix => 0
  | Zp2wEv.iy => 0
  | Zp2wEv.wx1 => 1
  | Zp2wEv.wy2 => 1
  | Zp2wEv.ry => 1
  | Zp2wEv.wy1 => 2
  | Zp2wEv.wx2 => 2
  | Zp2wEv.rx => 2

abbrev Zp2wWelt : Welt Zp2wEv := Welt.einfach Zp2wHart

def Zp2wRang : Zp2wEv → Nat
  | Zp2wEv.ix => 0
  | Zp2wEv.iy => 0
  | Zp2wEv.wx1 => 1
  | Zp2wEv.wy2 => 2
  | Zp2wEv.ry => 3
  | Zp2wEv.wy1 => 1
  | Zp2wEv.wx2 => 2
  | Zp2wEv.rx => 3

theorem Zp2wRb {r w : Zp2wEv} (h : Graph.rb Zp2wGraph r w) : False := by
  rcases h with ⟨w', f, m, _⟩
  cases w' <;> cases r <;> cases w <;> simp only [Zp2wGraph, Zp2wRf, Zp2wMo, reduceCtorEq, and_true, true_and, or_true, or_false, false_or, and_false, false_and, not_false_eq_true] at f m ⊢

theorem Zp2wPoLoc {a b : Zp2wEv} (h : poLoc Zp2wGraph Zp2wWelt a b) : (a = Zp2wEv.wy2 ∧ b = Zp2wEv.ry) ∨ (a = Zp2wEv.ix ∧ b = Zp2wEv.wx2) ∨ (a = Zp2wEv.ix ∧ b = Zp2wEv.rx) ∨ (a = Zp2wEv.iy ∧ b = Zp2wEv.wy1) ∨ (a = Zp2wEv.ix ∧ b = Zp2wEv.wx1) ∨ (a = Zp2wEv.wx2 ∧ b = Zp2wEv.rx) ∨ (a = Zp2wEv.iy ∧ b = Zp2wEv.ry) ∨ (a = Zp2wEv.iy ∧ b = Zp2wEv.wy2) := by
  rcases h with ⟨p, o⟩
  revert p o; cases a <;> cases b <;> simp only [Zp2wGraph, Zp2wPo, Zp2wLab, Graph.ort, Zp2wWelt, Welt.einfach, reduceCtorEq, and_true, true_and, or_true, or_false, false_or, and_false, false_and, not_false_eq_true] <;> decide

theorem Zp2wPpo {a b : Zp2wEv} (h : ppo Zp2wGraph Zp2wWelt a b) : poLoc Zp2wGraph Zp2wWelt a b :=
  ppoNurPoLoc Zp2wGraph Zp2wWelt (by intro e; cases e <;> decide) (by intro e; cases e <;> decide)
    (by intro e f hd; exact hd) (by intro e f hd; exact hd)
    (by intro e f hd; exact hd) (by intro e f hd; exact hd)
    (by intro e hr; cases e <;> simp only [Zp2wGraph, Zp2wLab, Graph.istRmw, reduceCtorEq] at hr) h

theorem Zp2wKonsistent : RvwmoKonsistent Zp2wGraph Zp2wWelt := by
  apply konsistentVonRang Zp2wGraph Zp2wWelt Zp2wRang Zp2wWf
  · intro a b h
    rcases h with hmo | hrf | hrb | hpo
    · rcases hmo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · exact False.elim (Zp2wRb hrb)
    · rcases Zp2wPoLoc hpo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro a b h
    rcases h with hmo | hrfe | hrb | hppo
    · rcases hmo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rcases hrfe with ⟨hrf, _⟩
      rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · exact False.elim (Zp2wRb hrb)
    · rcases Zp2wPpo hppo with hpol
      rcases Zp2wPoLoc hpol with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro r w x hp
    exact False.elim hp


/-- **2+2W in the allowed direction:** both threads see their own later store. -/
def ZweiPlusZweiWErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (W : Welt E), RvwmoKonsistent G W ∧
    ∃ wx₁V wy₂V ryV wy₁V wx₂V rxV : E,
      G.po wx₁V wy₂V ∧ G.po wy₂V ryV ∧ G.po wy₁V wx₂V ∧ G.po wx₂V rxV ∧
      G.rf wy₂V ryV ∧ G.rf wx₂V rxV ∧ G.mo wx₁V wx₂V ∧ G.mo wy₁V wy₂V

theorem zwei_plus_zwei_w_erlaubt : ZweiPlusZweiWErlaubtAussage := by
  refine ⟨Zp2wEv, Bool, Nat, Zp2wGraph, Zp2wWelt, Zp2wKonsistent, Zp2wEv.wx1, Zp2wEv.wy2, Zp2wEv.ry, Zp2wEv.wy1, Zp2wEv.wx2, Zp2wEv.rx,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Zp2wPo Zp2wEv.wx1 Zp2wEv.wy2; decide
  · show Zp2wPo Zp2wEv.wy2 Zp2wEv.ry; decide
  · show Zp2wPo Zp2wEv.wy1 Zp2wEv.wx2; decide
  · show Zp2wPo Zp2wEv.wx2 Zp2wEv.rx; decide
  · show Zp2wRf Zp2wEv.wy2 Zp2wEv.ry; decide
  · show Zp2wRf Zp2wEv.wx2 Zp2wEv.rx; decide
  · show Zp2wMo Zp2wEv.wx1 Zp2wEv.wx2; decide
  · show Zp2wMo Zp2wEv.wy1 Zp2wEv.wy2; decide

end Gabbro.Core.Katalog.Rows.RiscV
