/-
  File:      core/Core/Speicher/Litmus/Lowering/AArch64/Ordnung.lean
  Subject:   LOWERING PROOF, the ordering obligations from the instruction mapping. Each edge kind
             that RC11 orders is shown to be an `a64ob` step of the target when it is covered by
             the standard mapping: an external reads-from edge is observed-by; a po edge from an
             acquire load, to a release store, or from a relaxed load to a following store (the
             no-thin-air branch) is barrier/atomic-ordered-before. Together they discharge
             happens-before, psc and no-thin-air for the ordered fragment. Release sequences with
             relaxed members and internal coherence edges are named precisely in the report.
 -/
module

public import Core.Speicher.Litmus.Lowering.AArch64.Korrekt

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

variable {E F Ort Wert : Type} {G : Graph E Ort Wert} {H : Graph F Ort Wert}
  {Z : a64Zusatz F} {ab : E → F}

namespace LowerAArch64

/-- An external reads-from edge is observed-by (the `a64rfe` clause of `a64obs`). -/
theorem rf_extern_in_ob (L : LowerAArch64 G H Z ab) {a b : E} (hrf : G.rf a b) (hne : ¬ Z.gleich (ab a) (ab b)) :
    H.a64ob Z (ab a) (ab b) :=
  a64ob_von_schritt (a64obs_von_rfe ⟨(L.einbettung.rf a b).1 hrf, hne⟩)

/-- Program order leaving an acquire load is barrier-ordered-before (LDAR orders what follows). -/
theorem po_in_ob_of_liest_stark (L : LowerAArch64 G H Z ab) {a b : E} (hpo : G.po a b) (hl : G.liest a)
    (hs : (G.modus a).stark) : H.a64ob Z (ab a) (ab b) :=
  a64ob_von_schritt (a64bob_von_akquire ⟨L.akq a hl hs, (L.einbettung.po a b).1 hpo⟩)

/-- Program order entering a release store is barrier-ordered-before (STLR orders what precedes). -/
theorem po_in_ob_of_schreibt_stark (L : LowerAArch64 G H Z ab) {a b : E} (hpo : G.po a b) (hs : G.schreibt b)
    (hm : (G.modus b).stark) : H.a64ob Z (ab a) (ab b) :=
  a64ob_von_schritt (a64bob_von_freigabe ⟨(L.einbettung.po a b).1 hpo, L.frg b hs hm⟩)

/-- A release store before an acquire load is barrier-ordered-before (the AR clause). -/
theorem po_in_ob_of_freigabe_akquire (L : LowerAArch64 G H Z ab) {a b : E} (hpo : G.po a b) (ha : G.schreibt a)
    (hsa : (G.modus a).stark) (hb : G.liest b) (hsb : (G.modus b).stark) :
    H.a64ob Z (ab a) (ab b) :=
  a64ob_von_schritt (a64bob_von_ar ⟨L.frg a ha hsa, (L.einbettung.po a b).1 hpo,
    L.akq b hb hsb⟩)

/-- A relaxed load before a store is ordered by the branch dependency the lowering inserts. -/
theorem po_in_ob_of_relaxed_lesen (L : LowerAArch64 G H Z ab) {a b : E} (hpo : G.po a b) (hl : G.liest a)
    (hs : G.schreibt b) (hn : ¬ (G.modus a).stark) : H.a64ob Z (ab a) (ab b) := by
  exact a64ob_von_schritt (Or.inr (Or.inl (Or.inr (Or.inr
    (Or.inl ⟨L.ctrl a b hpo hl hs hn, (L.schreibt b).2 hs⟩)))))

/-- An event that neither reads nor writes can be lowered to an outside event, which the row does
    not order by program order. The ordering obligations below therefore assume a memory-only
    source. -/
def NurSpeicher (G : Graph E Ort Wert) : Prop := ∀ a, G.liest a ∨ G.schreibt a

/-- **Every program-order edge of a strong, fence-free, memory-only source is target-ordered.**
    The three clauses above cover all four possibilities for `(a, b)`. -/
theorem po_in_ob_of_stark (L : LowerAArch64 G H Z ab) (hf : G.OhneZaun) (hmem : NurSpeicher G)
    (hstark : ∀ a, (G.modus a).stark) {a b : E} (hpo : G.po a b) :
    H.a64ob Z (ab a) (ab b) := by
  rcases hmem a with hla | hsa
  · exact L.po_in_ob_of_liest_stark hpo hla (hstark a)
  · rcases hmem b with hlb | hsb
    · exact L.po_in_ob_of_freigabe_akquire hpo hsa (hstark a) hlb (hstark b)
    · exact L.po_in_ob_of_schreibt_stark hpo hsb (hstark b)

/-- **A direct synchronisation across contexts is target-ordered**: the source `rf` edge becomes
    an external reads-from edge. This is the synchronisation used by every `seq_cst` litmus below. -/
theorem sw_direkt_in_ob (L : LowerAArch64 G H Z ab) {a b : E} (hrf : G.rf a b) (ha : G.schreibt a) (hb : G.liest b)
    (hsa : (G.modus a).stark) (hsb : (G.modus b).stark)
    (hne : ¬ Z.gleich (ab a) (ab b)) : H.a64ob Z (ab a) (ab b) :=
  L.rf_extern_in_ob hrf hne

/-- Happens-before of a strong, fence-free, memory-only source with direct synchronisation is
    target-ordered: each `hb` step is program order or such a synchronisation. -/
theorem hb_in_ob_of_stark_direkt (L : LowerAArch64 G H Z ab) (hf : G.OhneZaun) (hmem : NurSpeicher G)
    (hstark : ∀ a, (G.modus a).stark)
    (hsw : ∀ a b, G.sw a b → G.rf a b ∧ ¬ Z.gleich (ab a) (ab b)) {a b : E}
    (h : G.hb a b) : H.a64ob Z (ab a) (ab b) := by
  have step : ∀ {x y : E}, G.hbSchritt x y → H.a64ob Z (ab x) (ab y) := by
    intro x y hstep
    rcases hstep with hpo | hswstep
    · exact L.po_in_ob_of_stark hf hmem hstark hpo
    · obtain ⟨hrf, hne⟩ := hsw x y hswstep
      obtain ⟨hsa, _, hlb, _, _⟩ := sw_klassisch (hf x) (hf y) hswstep
      exact L.sw_direkt_in_ob hrf hsa hlb (hstark x) (hstark y) hne
  induction h with
  | single h1 => exact step h1
  | tail _ h2 ih => exact a64ob_trans ih (step h2)

/-- No-thin-air of a strong, fence-free, memory-only source: every `po ∪ rf` step is ordered in the
    target (program order as above, reads-from by external visibility; an internal reads-from edge
    of a strong source is also program-ordered and thus covered). -/
theorem porf_in_ob_of_stark_direkt (L : LowerAArch64 G H Z ab) (hf : G.OhneZaun) (hmem : NurSpeicher G)
    (hstark : ∀ a, (G.modus a).stark)
    (hrf_ext : ∀ a b, G.rf a b → Z.gleich (ab a) (ab b) → G.po a b) {a b : E}
    (h : G.porf a b) : H.a64ob Z (ab a) (ab b) := by
  rcases h with hpo | hrf
  · exact L.po_in_ob_of_stark hf hmem hstark hpo
  · by_cases hne : Z.gleich (ab a) (ab b)
    · exact L.po_in_ob_of_stark hf hmem hstark (hrf_ext a b hrf hne)
    · exact L.rf_extern_in_ob hrf hne

end LowerAArch64

end Graph

end Gabbro.Core.Speicher
