/-
  File:      core/Core/Katalog/Rows/RiscV/Lowering/StandardVergleich.lean
  Subject:   COMPARISON of the cheap and the over-fenced mappings. The pinned `LowerRiscV` implies
             `LowerRiscVStandard` (dropping a requirement keeps a model), but not conversely: a
             graph with two relaxed stores to different locations satisfies every field of the cheap
             mapping while its program-order edge carries no compiler data. The cheap premise bundle
             is also satisfiable and non-degenerate on the seq_cst fixture.
 -/
module

public import Core.Katalog.Rows.RiscV.Lowering.StandardKorrekt
public import Core.Katalog.Rows.RiscV.Lowering.Erfuellbar

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV.Lowering

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph
open Gabbro.Core.Katalog.Rows.RiscV

variable {E F Ort Wert : Type} {G : Graph E Ort Wert} {H : Graph F Ort Wert}
  {W : Welt F} {ab : E → F}

/-- The over-fenced mapping implies the cheap one field by field. -/
theorem standardVonUeberfenzt (L : LowerRiscV G H W ab) : LowerRiscVStandard G H W ab where
  einbettung := L.einbettung
  ctrl := L.ctrl
  syncZaun := L.syncZaun
  scZaun := L.scZaun
  rfInternPo := L.rfInternPo
  hart_po := L.hart_po

/-! ## The cheap premise bundle is satisfiable -/

/-- The seq_cst fixture satisfies every field of the cheap mapping along the identity. -/
def rvScLowerStandard : LowerRiscVStandard RvScGraph RvScGraph RvScWelt (fun a => a) :=
  standardVonUeberfenzt rvScLower

/-- **The cheap correctness premise bundle is satisfiable and non-degenerate:** a lowered
    execution exists with two distinct events, and the target is RVWMO-consistent. -/
def LowerRiscVStandardErfuellbarAussage : Prop :=
  ∃ (E F Ort Wert : Type) (G : Graph E Ort Wert) (H : Graph F Ort Wert) (W : Welt F)
    (ab : E → F), LowerRiscVStandard G H W ab ∧ RvwmoKonsistent H W ∧
      Nonempty E ∧ (∃ a b : E, a ≠ b)

/-- The seq_cst fixture witnesses satisfiability of the bundle. -/
theorem lowerRiscVStandardErfuellbar : LowerRiscVStandardErfuellbarAussage :=
  ⟨RvScEv, RvScEv, Bool, Nat, RvScGraph, RvScGraph, RvScWelt, (fun a => a),
    rvScLowerStandard, RvScKonsistent, ⟨RvScEv.w0⟩,
    ⟨RvScEv.w0, RvScEv.w1, by decide⟩⟩

/-! ## The cheap mapping is strictly weaker -/

/-- Two relaxed stores to different locations in program order. -/
inductive ZweiRlxEv where
  | s0 | s1
  deriving DecidableEq, Repr

instance : Fintype ZweiRlxEv where
  elems := {ZweiRlxEv.s0, ZweiRlxEv.s1}
  complete := by intro x; cases x <;> simp only [Finset.mem_insert, Finset.mem_singleton,
    reduceCtorEq, or_true, true_or, false_or]

abbrev ZweiRlxLab : ZweiRlxEv → Etikett Bool Nat
  | ZweiRlxEv.s0 => ⟨.schreiben, false, .rlx, 0, 0⟩
  | ZweiRlxEv.s1 => ⟨.schreiben, false, .rlx, 0, 1⟩

abbrev ZweiRlxPo (a b : ZweiRlxEv) : Prop := a = ZweiRlxEv.s0 ∧ b = ZweiRlxEv.s1
abbrev ZweiRlxGraph : Graph ZweiRlxEv Bool Nat :=
  ⟨ZweiRlxLab, ZweiRlxPo, fun _ _ => False, ZweiRlxPo⟩
abbrev ZweiRlxWelt : Welt ZweiRlxEv := Welt.einfach (fun _ => 0)

/-- The identity lowering of the two-store graph satisfies the cheap mapping. -/
def zweiRlxLowerStandard : LowerRiscVStandard ZweiRlxGraph ZweiRlxGraph ZweiRlxWelt (fun a => a) where
  einbettung := identEinbettung ZweiRlxGraph
  ctrl := by
    intro a b hp hla
    cases a <;> simp only [ZweiRlxGraph, ZweiRlxLab, Graph.liest, Art.liest, reduceCtorEq] at hla
  syncZaun := by
    intro a h
    rcases h with ⟨hz, _⟩
    unfold Graph.istZaun at hz
    cases a <;> simp only [ZweiRlxGraph, ZweiRlxLab, reduceCtorEq] at hz
  scZaun := by
    intro a h
    rcases h with ⟨hz, _⟩
    unfold Graph.istZaun at hz
    cases a <;> simp only [ZweiRlxGraph, ZweiRlxLab, reduceCtorEq] at hz
  rfInternPo := by intro a b h; exact False.elim h
  hart_po := by
    intro a b h
    cases a <;> cases b <;> simp only [ZweiRlxPo, reduceCtorEq, and_true, true_and,
      and_false, false_and, or_true, true_or, or_false, false_or]

/-- The program-order edge of the two-store graph carries no compiler data: both accesses are
    relaxed, the target of the edge is not a store with a release annotation, neither is RCsc, the
    source is not a load, and there is no fence. -/
theorem zweiRlxKeineSicherung :
    ¬ poGesichert ZweiRlxGraph ZweiRlxGraph ZweiRlxWelt (fun a => a) ZweiRlxEv.s0 ZweiRlxEv.s1 := by
  intro h
  rcases h with h | h | h | h | h | h
  · simpa only [ZweiRlxGraph, ZweiRlxLab, Graph.liest, Art.liest, reduceCtorEq] using h.1
  · have hst : (ZweiRlxGraph.modus ZweiRlxEv.s1).stark := h.2.2
    simpa only [ZweiRlxGraph, ZweiRlxLab, Graph.modus, Modus.stark, reduceCtorEq] using hst
  · have hs : ZweiRlxGraph.sc ZweiRlxEv.s0 := h.1
    simpa only [ZweiRlxGraph, ZweiRlxLab, Graph.sc, Graph.modus, reduceCtorEq] using hs
  · rcases h with ⟨f, hf1, hf2, hf3⟩
    cases f <;> simp only [ZweiRlxGraph, ZweiRlxPo, reduceCtorEq, true_and, and_true] at hf1 hf3
    · simp only [ZweiRlxWelt, Welt.einfach, reduceCtorEq] at hf2
    · simp only [ZweiRlxWelt, Welt.einfach, reduceCtorEq] at hf2
  · simpa only [ZweiRlxGraph, ZweiRlxLab, Graph.liest, Art.liest, reduceCtorEq] using h.1
  · rcases h with ⟨f, hf, _, _, _⟩
    cases f <;> simp only [ZweiRlxGraph, ZweiRlxLab, Graph.istZaun, reduceCtorEq] at hf

/-- **The cheap mapping does not imply the over-fenced field.** The two-store execution satisfies
    every cheap field, yet one of its program-order edges carries no compiler data at all. -/
def LowerRiscVStandardNichtUeberfencedAussage : Prop :=
  ∃ (E F Ort Wert : Type) (G : Graph E Ort Wert) (H : Graph F Ort Wert) (W : Welt F)
    (ab : E → F), LowerRiscVStandard G H W ab ∧
      ∃ a b : E, G.po a b ∧ (G.liest a ∨ G.schreibt a) ∧ (G.liest b ∨ G.schreibt b) ∧
        ¬ poGesichert G H W ab a b

/-- The two relaxed stores witness strictness. -/
theorem lowerRiscVStandardNichtUeberfenced : LowerRiscVStandardNichtUeberfencedAussage := by
  refine ⟨ZweiRlxEv, ZweiRlxEv, Bool, Nat, ZweiRlxGraph, ZweiRlxGraph, ZweiRlxWelt,
    (fun a => a), zweiRlxLowerStandard, ?_⟩
  refine ⟨ZweiRlxEv.s0, ZweiRlxEv.s1, ?_, ?_, ?_, zweiRlxKeineSicherung⟩
  · exact ⟨rfl, rfl⟩
  · exact Or.inr trivial
  · exact Or.inr trivial

end Gabbro.Core.Katalog.Rows.RiscV.Lowering
