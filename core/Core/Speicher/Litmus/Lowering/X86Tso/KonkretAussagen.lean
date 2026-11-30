/-
  File:      core/Core/Speicher/Litmus/Lowering.X86Tso.KonkretAussagen.lean
  Subject:   Non-vacuity statements for the x86-TSO lowering. One concrete source graph with four
             contexts, an acquire/release synchronisation, a `seq_cst` fence, an `seq_cst` write
             with a following event, and a LOCK'd update instantiates every field of `Abbildung`
             at once, so none of the correctness theorems is proved from an empty premise.
-/
module

public import Core.Speicher.Litmus.Lowering.X86Tso.KonkretKonsistent

@[expose] public section

namespace Gabbro.Core.Speicher.Litmus.Lowering.X86Tso

local macro "sx_klein" : tactic => `(tactic| simp only [sxGraph, sxLab, sxPo, sxRf, sxMo, Graph.po, Graph.rf, Graph.mo, Graph.schreibt, Graph.liest, Graph.modus, Graph.istZaun, Graph.istSCZaun, Graph.istRmw, Graph.sc, Modus.stark, Modus.atomar, Art.schreibt, Art.liest, reduceCtorEq] <;> decide)

/-- **The lowering with an SC fence is satisfiable and non-trivial.** The source has an
    `seq_cst` fence, a non-`seq_cst` fence, a real release/acquire synchronisation with a reads-from
    edge, and two program-order incomparable events in different contexts. -/
def XLowerErfuellbarScFenceAussage : Prop :=
  ∃ (F E Ort Wert : Type) (H : Graph F Ort Wert) (G : Graph E Ort Wert) (g : F → E),
    Abbildung H G g ∧ G.XtsoKonsistent ∧
    (∃ a, H.istSCZaun a) ∧ (∃ a, H.istZaun a ∧ ¬ H.istSCZaun a) ∧
    (∃ w r, H.sw w r ∧ H.rf w r) ∧
    ∃ a b : F, a ≠ b ∧ ¬ H.po a b ∧ ¬ H.po b a

theorem xlower_erfuellbar_scFence : XLowerErfuellbarScFenceAussage := by
  have hsw : sxGraph.sw .wr .rr := by
    refine ⟨.wr, .wr, .rr, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Or.inl ⟨rfl, by sx_klein, by sx_klein⟩
    · exact Graph.Rs.selbst (by sx_klein) (by sx_klein)
    · change sxRf .wr .rr
      decide
    · change (sxLab .rr).modus.atomar
      sx_klein
    · change (sxLab .rr).art.liest
      sx_klein
    · exact Or.inl ⟨rfl, by sx_klein, by sx_klein⟩
  have hrf : sxGraph.rf .wr .rr := by
    change sxRf .wr .rr
    decide
  refine ⟨SxEreignis, TxEreignis, Bool, Nat, sxGraph, txGraph, sxZuTx, sxAbbildung,
    txXtsoKonsistent, ?_, ?_, ?_, ?_⟩
  · exact ⟨.fs, by sx_klein⟩
  · exact ⟨.fr, by sx_klein, by sx_klein⟩
  · exact ⟨.wr, .rr, hsw, hrf⟩
  · refine ⟨.rr, .ws, ?_, ?_, ?_⟩
    · decide
    · change ¬ sxPo .rr .ws
      decide
    · change ¬ sxPo .ws .rr
      decide

/-- **Every field of `Abbildung` has a satisfiable active case.** The same graph exercises the
    non-fence label, a non-SC fence, an SC write with a later event, program order, reads-from,
    modification order and an SC fence. -/
def XLowerFelderErfuellbarAussage : Prop :=
  ∃ (F E Ort Wert : Type) (H : Graph F Ort Wert) (G : Graph E Ort Wert) (g : F → E),
    Abbildung H G g ∧ G.XtsoKonsistent ∧
    (∃ a, ¬ H.istZaun a ∧ (H.modus a = .rlx ∨ H.modus a = .ra)) ∧
    (∃ a, H.istZaun a ∧ ¬ H.istSCZaun a) ∧
    (∃ a b, H.schreibt a ∧ H.sc a ∧ H.po a b) ∧
    (∃ a b, H.po a b) ∧ (∃ a b, H.rf a b) ∧ (∃ a b, H.mo a b) ∧
    (∃ a, H.istSCZaun a) ∧ (∃ a, H.istRmw a)

theorem xlower_felder_erfuellbar : XLowerFelderErfuellbarAussage := by
  refine ⟨SxEreignis, TxEreignis, Bool, Nat, sxGraph, txGraph, sxZuTx, sxAbbildung,
    txXtsoKonsistent, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨.ns, by sx_klein, Or.inl rfl⟩
  · exact ⟨.fr, by sx_klein, by sx_klein⟩
  · exact ⟨.ws, .ns, by sx_klein, by sx_klein, by sx_klein⟩
  · exact ⟨.fr, .wr, by sx_klein⟩
  · exact ⟨.wr, .rr, by sx_klein⟩
  · exact ⟨.xi, .wr, by sx_klein⟩
  · exact ⟨.fs, by sx_klein⟩
  · exact ⟨.ru, by sx_klein⟩

end Gabbro.Core.Speicher.Litmus.Lowering.X86Tso
