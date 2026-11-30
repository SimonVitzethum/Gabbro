/-
  File:      core/Core/Speicher/Litmus/Lowering.X86Tso.Konkret.lean
  Subject:   A concrete satisfiable x86-TSO lowering with every field exercised: relaxed, acquire
             and release accesses, acquire/release fences (invisible no-ops), a `seq_cst` fence
             (MFENCE), a `seq_cst` write with an inserted MFENCE before its successor, and a LOCK'd
             update. The source has four contexts and a release/acquire synchronisation with a real
             reads-from edge. The target is the source with two no-op images and one extra barrier.
-/
module

public import Core.Speicher.Litmus.Lowering.X86Tso.Abbildung

@[expose] public section

namespace Gabbro.Core.Speicher.Litmus.Lowering.X86Tso

/-- The source events: an initial write, a release fence and write (thread 1), an acquire read,
    an acquire fence and an `seq_cst` fence (thread 2), an `seq_cst` write and its successor
    (thread 3), and a LOCK'd update (thread 4). -/
inductive SxEreignis where
  | xi | fr | wr | rr | fa | fs | ws | ns | ru
  deriving DecidableEq, Repr

/-- The target events: the images of the source events (`nfr`, `nfa` are the no-op fence images)
    and the MFENCE `zs` inserted after the `seq_cst` write. -/
inductive TxEreignis where
  | xi' | nfr | wr' | rr' | nfa | fs' | ws' | zs | ns' | ru'
  deriving DecidableEq, Repr

/-- The event map: acquire/release fences become no-ops, all other events keep their kind, and an
    `seq_cst` fence is itself a fence in the target. -/
def sxZuTx : SxEreignis → TxEreignis
  | .xi => .xi'
  | .fr => .nfr
  | .wr => .wr'
  | .rr => .rr'
  | .fa => .nfa
  | .fs => .fs'
  | .ws => .ws'
  | .ns => .ns'
  | .ru => .ru'

def sxLab : SxEreignis → Etikett Bool Nat
  | .xi => ⟨.schreiben, false, .na, 0, 0⟩
  | .fr => ⟨.zaun, false, .ra, 0, 0⟩
  | .wr => ⟨.schreiben, false, .ra, 0, 1⟩
  | .rr => ⟨.lesen, false, .ra, 1, 0⟩
  | .fa => ⟨.zaun, false, .ra, 0, 0⟩
  | .fs => ⟨.zaun, false, .sc, 0, 0⟩
  | .ws => ⟨.schreiben, false, .sc, 0, 2⟩
  | .ns => ⟨.lesen, false, .rlx, 2, 0⟩
  | .ru => ⟨.rmw, false, .rlx, 2, 3⟩

def txLab : TxEreignis → Etikett Bool Nat
  | .xi' => ⟨.schreiben, false, .na, 0, 0⟩
  | .nfr => ⟨.aussen, false, .ra, 0, 0⟩
  | .wr' => ⟨.schreiben, false, .ra, 0, 1⟩
  | .rr' => ⟨.lesen, false, .ra, 1, 0⟩
  | .nfa => ⟨.aussen, false, .ra, 0, 0⟩
  | .fs' => ⟨.zaun, false, .sc, 0, 0⟩
  | .ws' => ⟨.schreiben, false, .sc, 0, 2⟩
  | .zs => ⟨.zaun, false, .sc, 0, 0⟩
  | .ns' => ⟨.lesen, false, .rlx, 2, 0⟩
  | .ru' => ⟨.rmw, false, .rlx, 2, 3⟩

abbrev sxPo (a b : SxEreignis) : Prop :=
  (a = .xi ∧ b ≠ .xi) ∨ (a = .fr ∧ b = .wr) ∨
    (a = .rr ∧ (b = .fa ∨ b = .fs)) ∨ (a = .fa ∧ b = .fs) ∨ (a = .ws ∧ b = .ns)

abbrev txPo (a b : TxEreignis) : Prop :=
  (a = .xi' ∧ b ≠ .xi') ∨ (a = .nfr ∧ b = .wr') ∨
    (a = .rr' ∧ (b = .nfa ∨ b = .fs')) ∨ (a = .nfa ∧ b = .fs') ∨
    (a = .ws' ∧ (b = .zs ∨ b = .ns')) ∨ (a = .zs ∧ b = .ns')

abbrev sxRf (a b : SxEreignis) : Prop :=
  (a = .wr ∧ b = .rr) ∨ (a = .ws ∧ b = .ns) ∨ (a = .ws ∧ b = .ru)

abbrev txRf (a b : TxEreignis) : Prop :=
  (a = .wr' ∧ b = .rr') ∨ (a = .ws' ∧ b = .ns') ∨ (a = .ws' ∧ b = .ru')

abbrev sxMo (a b : SxEreignis) : Prop :=
  (a = .xi ∧ b = .wr) ∨ (a = .xi ∧ b = .ws) ∨ (a = .xi ∧ b = .ru) ∨
    (a = .wr ∧ b = .ws) ∨ (a = .wr ∧ b = .ru) ∨ (a = .ws ∧ b = .ru)

abbrev txMo (a b : TxEreignis) : Prop :=
  (a = .xi' ∧ b = .wr') ∨ (a = .xi' ∧ b = .ws') ∨ (a = .xi' ∧ b = .ru') ∨
    (a = .wr' ∧ b = .ws') ∨ (a = .wr' ∧ b = .ru') ∨ (a = .ws' ∧ b = .ru')

def sxGraph : Graph SxEreignis Bool Nat := ⟨sxLab, sxPo, sxRf, sxMo⟩

def txGraph : Graph TxEreignis Bool Nat := ⟨txLab, txPo, txRf, txMo⟩

theorem sxZuTx_inj : Function.Injective sxZuTx := by
  intro a b h
  cases a <;> cases b <;> simp only [sxZuTx, reduceCtorEq] at h ⊢ <;> contradiction

/-- The target graph is the lowering of the source graph. -/
def sxAbbildung : Abbildung sxGraph txGraph sxZuTx where
  inj := sxZuTx_inj
  lab := by
    intro a hn
    cases a <;> simp only [sxGraph, txGraph, sxLab, txLab, sxZuTx, Graph.istZaun,
      reduceCtorEq] at hn ⊢ <;> contradiction
  zaun := by
    intro a hz hnsc
    cases a <;> simp only [sxGraph, txGraph, sxLab, txLab, sxZuTx, Graph.istZaun,
      Graph.istSCZaun, Graph.modus, Graph.liest, Graph.schreibt, Graph.barriere,
      Graph.istRmw, Art.liest, Art.schreibt, reduceCtorEq, not_false_eq_true,
      not_true_eq_false, false_or, or_false, true_or, or_true, false_and, and_false,
      true_and, and_true] at hz hnsc ⊢ <;> contradiction
  po := by
    intro a b
    cases a <;> cases b <;>
      simp only [sxGraph, txGraph, sxZuTx, sxPo, txPo, reduceCtorEq, iff_true, iff_false,
        not_false_eq_true, not_true_eq_false] <;> decide
  rf := by
    intro a b
    cases a <;> cases b <;>
      simp only [sxGraph, txGraph, sxZuTx, sxRf, txRf, reduceCtorEq, iff_true, iff_false,
        not_false_eq_true, not_true_eq_false] <;> decide
  mo := by
    intro a b
    cases a <;> cases b <;>
      simp only [sxGraph, txGraph, sxZuTx, sxMo, txMo, reduceCtorEq, iff_true, iff_false,
        not_false_eq_true, not_true_eq_false] <;> decide
  scSchreiben := by
    intro a b hs hsc hp
    have ha : a = .ws := by
      cases a <;> simp only [sxGraph, sxLab, Graph.schreibt, Graph.sc, Graph.modus,
        Art.schreibt, reduceCtorEq] at hs hsc ⊢ <;> contradiction
    subst a
    have hb : b = .ns := by
      cases b <;> simp only [sxGraph, sxPo, reduceCtorEq] at hp ⊢ <;> contradiction
    subst b
    right
    refine ⟨TxEreignis.zs, ?_, ?_, ?_⟩ <;>
      simp only [txGraph, txLab, Graph.barriere, Graph.istZaun, Graph.istRmw, sxGraph,
        sxZuTx, sxPo, txPo, reduceCtorEq, not_false_eq_true, not_true_eq_false,
        false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true] <;>
      decide
  scZaun := by
    intro a hz
    cases a <;> simp only [sxGraph, sxLab, Graph.istSCZaun, Graph.istZaun, Graph.modus,
      txGraph, txLab, sxZuTx, reduceCtorEq] at hz ⊢ <;> contradiction

end Gabbro.Core.Speicher.Litmus.Lowering.X86Tso
