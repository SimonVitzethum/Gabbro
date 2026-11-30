/-
  File:      core/Core/Speicher/Litmus/Lowering/AArch64/KohaerenzQuer.lean
  Subject:   CROSS-CONTEXT COHERENCE of the RC11-to-AArch64 lowering: the contraction of the
             mixed ordered-before / internal-visibility cycle. Foundational steps: observed-by
             steps are internal; program order between two writes of one location is
             modification order; a release sequence carries a release head to an ordered-before
             endpoint; a fence-free synchronisation is ordered-before or internal.
 -/
module

public import Core.Speicher.Litmus.Lowering.AArch64.Ob

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

variable {E F Ort Wert : Type} {G : Graph E Ort Wert} {H : Graph F Ort Wert}
  {Z : a64Zusatz F} {ab : E → F}

namespace LowerAArch64

/-- Every observed-by step is an internal-visibility step of the target. -/
theorem obs_intern {x y : F} (h : H.a64obs Z x y) : H.a64internSchritt x y := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr h.1)
  · exact Or.inr (Or.inl (Or.inl h.1))
  · exact Or.inr (Or.inl (Or.inr h.1))

/-- Program order between two writes of one location is modification order: the opposite
    modification order would close an internal-visibility cycle with the same-location program
    order. -/
theorem po_mo (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    {a b : E} (hpo : G.po a b) (hwa : G.schreibt a) (hwb : G.schreibt b)
    (ho : G.ort a = G.ort b) : G.mo a b := by
  have hw : G.Wohlgeformt := L.wf hk
  have hne : a ≠ b := by
    intro he
    subst b
    exact hw.po_irrefl a hpo
  rcases hw.mo_total a b hwa hwb ho hne with h | h
  · exact h
  · exfalso
    have hpoloc : H.a64poLoc (ab a) (ab b) := by
      refine ⟨(L.einbettung.po a b).1 hpo, ?_⟩
      rw [L.ort, L.ort, ho]
    have hca : H.a64ca (ab b) (ab a) := Or.inr ((L.einbettung.mo b a).1 h)
    exact hk.intern (ab a) (Relation.TransGen.trans
      (.single (Or.inl hpoloc)) (.single (Or.inr (Or.inl hca))))

/-- Modification order between two `seq_cst` writes is ordered-before. An external step is
    observed-by; an internal one forces program order by the context clause, because the opposite
    program order would close an internal-visibility cycle with the modification order. -/
theorem mo_sc_in_ob (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    {a b : E} (hsa : G.sc a) (hsb : G.sc b) (hmo : G.mo a b) :
    H.a64ob Z (ab a) (ab b) := by
  have hw : G.Wohlgeformt := L.wf hk
  by_cases hgl : Z.gleich (ab a) (ab b)
  · rcases L.gleich_po a b hgl with heq | hpo | hpo
    · subst b
      exact False.elim (hw.mo_irrefl a hmo)
    · exact L.po_sc_in_ob hsa hsb (Or.inr (hw.mo_schreibt _ _ hmo).1)
        (Or.inr (hw.mo_schreibt _ _ hmo).2) hpo
    · exfalso
      have hpoloc : H.a64poLoc (ab b) (ab a) := by
        refine ⟨(L.einbettung.po b a).1 hpo, ?_⟩
        rw [L.ort, L.ort, (hw.mo_ort _ _ hmo).symm]
      have hca : H.a64ca (ab a) (ab b) := Or.inr ((L.einbettung.mo a b).1 hmo)
      exact hk.intern (ab b) (Relation.TransGen.trans
        (.single (Or.inl hpoloc)) (.single (Or.inr (Or.inl hca))))
  · exact a64ob_von_schritt (a64obs_von_coe ⟨(L.einbettung.mo a b).1 hmo, hgl⟩)

/-- Reads-before between two `seq_cst` accesses is ordered-before, by the same argument as for
    modification order. -/
theorem rb_sc_in_ob (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    {a b : E} (hsa : G.sc a) (hsb : G.sc b) (hrb : G.rb a b) :
    H.a64ob Z (ab a) (ab b) := by
  have hw : G.Wohlgeformt := L.wf hk
  by_cases hgl : Z.gleich (ab a) (ab b)
  · rcases L.gleich_po a b hgl with heq | hpo | hpo
    · subst b
      exact False.elim (hrb.choose_spec.2.2 rfl)
    · exact L.po_sc_in_ob hsa hsb
        (Or.inl (hw.rf_liest _ _ hrb.choose_spec.1)) (Or.inr (rb_schreibt hw hrb)) hpo
    · exfalso
      have hpoloc : H.a64poLoc (ab b) (ab a) := by
        refine ⟨(L.einbettung.po b a).1 hpo, ?_⟩
        rw [L.ort, L.ort, (rb_ort hw hrb).symm]
      have hca : H.a64ca (ab a) (ab b) := Or.inl ((L.rb_vorwaerts hrb))
      exact hk.intern (ab b) (Relation.TransGen.trans
        (.single (Or.inl hpoloc)) (.single (Or.inr (Or.inl hca))))
  · exact a64ob_von_schritt (a64obs_von_fre ⟨(L.rb_vorwaerts hrb), hgl⟩)

/-- An `hb` path split at synchronisations: maximal program-order segments (nonempty transitive
    paths) joined by `sw` edges. The constructors place a segment before, between or after
    synchronisations and keep the decomposition a subsequence of the original path. -/
inductive HbFolge (G : Graph E Ort Wert) : E → E → Prop where
  | sw {a b : E} (h : G.sw a b) : HbFolge G a b
  | po_vor {a b c : E} (hpo : Relation.TransGen G.po a b) (h : HbFolge G b c) : HbFolge G a c
  | po_nach {a b c : E} (h : HbFolge G a b) (hpo : Relation.TransGen G.po b c) : HbFolge G a c
  | sw_nach {a b c : E} (h : HbFolge G a b) (hsw : G.sw b c) : HbFolge G a c

/-- The decomposition covers every `hb` path with at least one synchronisation. -/
theorem hbMitSw_folge {a b : E} (h : HbMitSw G a b) : HbFolge G a b := by
  induction h with
  | sw hsw => exact .sw hsw
  | po_link hpo _ ih => exact .po_vor (.single hpo) ih
  | step _ hstep ih =>
      rcases hstep with hpo | hsw
      · exact .po_nach ih (.single hpo)
      · exact .sw_nach ih hsw

/-- Every decomposed path is a program-order segment followed by more, and begins and ends in an
    access when the endpoints do; the intermediate nodes are joined by program order or a
    synchronisation. -/
theorem hbFolge_als_pfad (L : LowerAArch64 G H Z ab) {a b : E} (h : HbFolge G a b) : G.hb a b := by
  induction h with
  | sw hsw => exact G.hb_von_sw hsw
  | po_vor hpo _ ih =>
      exact G.hb_trans (transGen_vereinfacht
        (transGen_mono (fun _ _ hp => G.hb_von_po hp) hpo)) ih
  | po_nach _ hpo ih =>
      exact G.hb_trans ih (transGen_vereinfacht
        (transGen_mono (fun _ _ hp => G.hb_von_po hp) hpo))
  | sw_nach _ hsw ih => exact G.hb_trans ih (G.hb_von_sw hsw)

/-- A release sequence stays at its head's modification order: the head equals the last write of
    the sequence or precedes it in modification order. An internal reads-from step into a relaxed
    update is covered by the row's `liest_vorher` clause, so the update is placed after the write
    it reads. -/
theorem rs_mo_oder_gleich (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    {w x : E} (h : G.Rs w x) : w = x ∨ G.mo w x := by
  have hw : G.Wohlgeformt := L.wf hk
  induction h with
  | selbst _ _ => exact Or.inl rfl
  | po hs hpo hx ho _ =>
      rename_i xmid
      exact Or.inr (L.po_mo hk hpo hs hx ho.symm)
  | rmw hrs hrf hu ih =>
      rename_i xmid umid
      rcases ih with heq | hmowx
      · subst xmid
        exact Or.inr (L.liest_vorher hk w umid hrf hu)
      · exact Or.inr (hw.mo_trans _ _ _ hmowx (L.liest_vorher hk xmid umid hrf hu))

/-- A release store carries every program-order predecessor into ordered-before each member of its
    release sequence. A member is either external modification order (an observed-by step) or an
    internal coherence successor of the release, which the release-sequence clause of `a64bob`
    orders. A final relaxed read-modify-write therefore does not stop the ordered path: its
    internal reads-from step is replaced by the release's coherence step to the update. -/
theorem rs_ob_von_po_freigabe (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    {a w x : E} (hpo : G.po a w) (hfr : H.a64istFreigabe (ab w)) (h : G.Rs w x) :
    H.a64ob Z (ab a) (ab x) := by
  have hw : G.Wohlgeformt := L.wf hk
  have hobaw : H.a64ob Z (ab a) (ab w) :=
    a64ob_von_schritt (a64bob_von_freigabe ⟨(L.einbettung.po a w).1 hpo, hfr⟩)
  induction h with
  | selbst _ _ => exact hobaw
  | po hs hpow hx ho hat =>
      rename_i xmid
      have hmowl : G.mo w xmid := L.po_mo hk hpow hs hx ho.symm
      by_cases hgl : Z.gleich (ab w) (ab xmid)
      · exact a64ob_von_schritt (a64bob_von_freigabe_coi
          ⟨ab w, (L.einbettung.po a w).1 hpo, hfr,
            ⟨(L.einbettung.mo w xmid).1 hmowl, hgl⟩⟩)
      · exact a64ob_trans hobaw
          (a64ob_von_schritt (a64obs_von_coe ⟨(L.einbettung.mo w xmid).1 hmowl, hgl⟩))
  | rmw hrs hrf hu ih =>
      rename_i xmid umid
      have hmowu : G.mo w umid := by
        rcases L.rs_mo_oder_gleich hk hrs with heq | hmowx
        · subst xmid
          exact L.liest_vorher hk w umid hrf hu
        · exact hw.mo_trans _ _ _ hmowx (L.liest_vorher hk xmid umid hrf hu)
      by_cases hgl : Z.gleich (ab w) (ab umid)
      · exact a64ob_von_schritt (a64bob_von_freigabe_coi
          ⟨ab w, (L.einbettung.po a w).1 hpo, hfr,
            ⟨(L.einbettung.mo w umid).1 hmowu, hgl⟩⟩)
      · exact a64ob_trans hobaw
          (a64ob_von_schritt (a64obs_von_coe ⟨(L.einbettung.mo w umid).1 hmowu, hgl⟩))

/-- Partial SC is ordered-before whenever happens-before is. A fence-free source has only `seq_cst`
    accesses at the ends of `psc`; its SC base is program order, an `hb` segment, or a coherence
    edge. The two program-order sides of the `po ; hb ; po` case are themselves `hb` edges, so the
    hypothesis carries them; modification order and reads-before between `seq_cst` accesses are
    ordered by the observed-by clause. -/
theorem psc_in_ob_von_hb (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    (hf : G.OhneZaun) (hhb : ∀ a b, G.hb a b → H.a64ob Z (ab a) (ab b))
    {a b : E} (h : G.psc a b) : H.a64ob Z (ab a) (ab b) := by
  rcases h with ⟨c, d, hscb, hl, hr⟩ | ⟨hza, _, _⟩
  · have hna : ¬ G.istZaun a := hf a
    have hnb : ¬ G.istZaun b := hf b
    have hsca : G.sc a := by
      rcases hl with ⟨hs, _⟩ | ⟨hz, _⟩
      · exact hs
      · exact False.elim (hna hz.1)
    have hscb' : G.sc b := by
      rcases hr with ⟨hs, _⟩ | ⟨hz, _⟩
      · exact hs
      · exact False.elim (hnb hz.1)
    have haec : a = c := by
      rcases hl with ⟨_, rfl⟩ | ⟨hz, _⟩
      · rfl
      · exact False.elim (hna hz.1)
    have hbed : d = b := by
      rcases hr with ⟨_, rfl⟩ | ⟨hz, _⟩
      · rfl
      · exact False.elim (hnb hz.1)
    subst c
    subst d
    rcases hscb with hpo | ⟨c', d', hpoac, _, hcd, hpod, _⟩ | ⟨hh, _⟩ | hmo | hrb
    · exact hhb a b (G.hb_von_po hpo)
    · exact a64ob_trans (hhb a c' (G.hb_von_po hpoac))
        (a64ob_trans (hhb c' d' hcd) (hhb d' b (G.hb_von_po hpod)))
    · exact hhb a b hh
    · exact L.mo_sc_in_ob hk hsca hscb' hmo
    · exact L.rb_sc_in_ob hk hsca hscb' hrb
  · exact False.elim (hf a hza.1)

end LowerAArch64

end Graph

end Gabbro.Core.Speicher
