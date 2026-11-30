/-
  File:      core/Core/Speicher/Litmus/Lowering/AArch64/Fragment.lean
  Subject:   A CORRECTNESS FRAGMENT WITH NO ORDERING HYPOTHESIS. For a strong, fence-free,
             memory-only source with direct synchronisation, every RC11 obligation is discharged
             from the mapping alone: happens-before, extended coherence and partial SC are carried
             into target ordered-before, no-thin-air and happens-before irreflexivity are already
             mapping consequences. This removes all four ordering hypotheses of the conditional
             statement on that fragment and is the pattern the unconditional statement extends.
  -/
module

public import Core.Speicher.Litmus.Lowering.AArch64.Ob
public import Core.Speicher.Litmus.Lowering.AArch64.Ordnung

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

variable {E F Ort Wert : Type} {G : Graph E Ort Wert} {H : Graph F Ort Wert}
  {Z : a64Zusatz F} {ab : E → F}

namespace LowerAArch64

/-- An extended-coherence step of a strong source is target-ordered: an external step is observed-by,
    an internal one is program order (the mapping's context clause), which a strong source orders. -/
theorem eco_schritt_in_ob_of_stark (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    (hf : G.OhneZaun) (hmem : NurSpeicher G) (hstark : ∀ a, (G.modus a).stark) {a b : E}
    (h : G.ecoSchritt a b) : H.a64ob Z (ab a) (ab b) := by
  have hw : G.Wohlgeformt := L.wf hk
  rcases h with hrf | hmo | hrb
  · by_cases hgl : Z.gleich (ab a) (ab b)
    · exact L.po_in_ob_of_stark hf hmem hstark (L.rf_intern_po hrf hgl)
    · exact L.rf_extern_in_ob hrf hgl
  · by_cases hgl : Z.gleich (ab a) (ab b)
    · exact L.po_in_ob_of_stark hf hmem hstark (L.internSchritt_eco_po hk hw
        (Or.inr (Or.inl hmo)) hgl)
    · exact a64ob_von_schritt (a64obs_von_coe ⟨(L.einbettung.mo a b).1 hmo, hgl⟩)
  · by_cases hgl : Z.gleich (ab a) (ab b)
    · exact L.po_in_ob_of_stark hf hmem hstark (L.internSchritt_eco_po hk hw
        (Or.inr (Or.inr hrb)) hgl)
    · exact a64ob_von_schritt (a64obs_von_fre ⟨(L.einbettung.rb hrb), hgl⟩)

/-- Extended coherence of a strong source is target-ordered. -/
theorem eco_in_ob_of_stark (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    (hf : G.OhneZaun) (hmem : NurSpeicher G) (hstark : ∀ a, (G.modus a).stark) {a b : E}
    (h : G.eco a b) : H.a64ob Z (ab a) (ab b) := by
  induction h with
  | single hst => exact L.eco_schritt_in_ob_of_stark hk hf hmem hstark hst
  | tail _ hst ih => exact a64ob_trans ih (L.eco_schritt_in_ob_of_stark hk hf hmem hstark hst)

/-- The SC base of a strong, fence-free source with direct synchronisation is target-ordered. -/
theorem scb_in_ob_of_stark (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    (hf : G.OhneZaun) (hmem : NurSpeicher G) (hstark : ∀ a, (G.modus a).stark)
    (hsw : ∀ a b, G.sw a b → G.rf a b ∧ ¬ Z.gleich (ab a) (ab b)) {a b : E}
    (h : G.scb a b) : H.a64ob Z (ab a) (ab b) := by
  rcases h with hpo | ⟨c, d, hac, _, hcd, hdb, _⟩ | ⟨hhb, _⟩ | hmo | hrb
  · exact L.po_in_ob_of_stark hf hmem hstark hpo
  · exact a64ob_trans (L.po_in_ob_of_stark hf hmem hstark hac)
      (a64ob_trans (L.hb_in_ob_of_stark_direkt hf hmem hstark hsw hcd)
        (L.po_in_ob_of_stark hf hmem hstark hdb))
  · exact L.hb_in_ob_of_stark_direkt hf hmem hstark hsw hhb
  · exact L.eco_schritt_in_ob_of_stark hk hf hmem hstark (Or.inr (Or.inl hmo))
  · exact L.eco_schritt_in_ob_of_stark hk hf hmem hstark (Or.inr (Or.inr hrb))

/-- Partial SC of a strong, fence-free source with direct synchronisation is target-ordered. -/
theorem psc_in_ob_of_stark (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    (hf : G.OhneZaun) (hmem : NurSpeicher G) (hstark : ∀ a, (G.modus a).stark)
    (hsw : ∀ a b, G.sw a b → G.rf a b ∧ ¬ Z.gleich (ab a) (ab b)) {a b : E}
    (h : G.psc a b) : H.a64ob Z (ab a) (ab b) := by
  rcases h with ⟨c, d, hscb, hl, hr⟩ | ⟨hza, _, _⟩
  · have haeq : a = c := by
      rcases hl with ⟨_, rfl⟩ | ⟨hza, _⟩
      · rfl
      · exact False.elim (hf a hza.1)
    have hbeq : b = d := by
      rcases hr with ⟨_, rfl⟩ | ⟨hzb, _⟩
      · rfl
      · exact False.elim (hf b hzb.1)
    subst a
    subst b
    exact L.scb_in_ob_of_stark hk hf hmem hstark hsw hscb
  · exact False.elim (hf a hza.1)

/-- **Correctness of the strong, fence-free fragment from the mapping alone.** No ordering
    hypothesis is assumed: every obligation is carried by the lowering. -/
theorem konsistent_von_ob_stark (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    (hf : G.OhneZaun) (hmem : NurSpeicher G) (hstark : ∀ a, (G.modus a).stark)
    (hsw : ∀ a b, G.sw a b → G.rf a b ∧ ¬ Z.gleich (ab a) (ab b)) : G.Konsistent where
  wf := L.wf hk
  hb_irrefl := L.hb_irrefl_aus_abbildung hk
  kohaerent := by
    intro a b hh he
    exact hk.extern (ab a) (a64ob_trans
      (L.hb_in_ob_of_stark_direkt hf hmem hstark hsw hh)
      (L.eco_in_ob_of_stark hk hf hmem hstark he))
  atomar := L.atomar hk
  psc := by
    intro a ha
    exact a64ob_azyklisch hk (ab a) (transGen_abbild ab
      (fun x y hxy => L.psc_in_ob_of_stark hk hf hmem hstark hsw hxy) ha)
  ohneLB := L.ohneLB_aus_abbildung hk
  liest_vorher := L.liest_vorher hk

end LowerAArch64

end Graph

end Gabbro.Core.Speicher

/-
  OPEN STEP (unconditional coherence and psc). The fragment above orders every edge of a strong,
  fence-free source, so both `hb` and `eco` lie in `a64ob` and the row's irreflexivity closes the
  cycle. A relaxed source has two gaps, both cross-location program-order segments:

    (1) Coherence `hb a b ∧ eco b a`. Every `sw` between accesses is internal (Ob.lean) and every
    `eco` path is internal, so the only non-internal edges are cross-location `po` segments in the
    `hb` path. Those segments run into a release head or out of an acquire tail of a `sw`, and are
    ordered by `a64bob` (`po;[L]`, `[A];po`, `[L];po;[A]`) or, when they start at a relaxed read,
    by the branch in `Z.ctrl`. The missing lemma is the contraction of a mixed `ob`/internal cycle
    to one of the row's two axioms; the case split is: a same-location segment `u po v` between
    `ob` segments closes in `a64bob` if it begins at an acquire or ends at a release, and otherwise
    its endpoints are plain accesses of one location and the rest of the cycle closes in
    `a64internSchritt`. No counterexample to the mapping has been found.

    (2) `psc` with relaxed members or `seq_cst` fences. Same cross-location segments plus
    `a64bob_von_dmb_voll` for fence endpoints; the fragment proof above is the pattern.
-/
