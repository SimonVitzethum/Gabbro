/-
  File:      core/Core/Speicher/Litmus/Imm/RC11.lean
  Subject:   THE INTERMEDIATE MEMORY MODEL (IMM), part 3: the source side. `ImmZuRC11` records the
             RC11-to-IMM translation at the event level, and `imm_to_rc11` proves that an
             IMM-consistent graph produced by that translation is RC11-consistent (Theorem 1 of
             Podkopaev/Lahav/Vafeiadis, POPL 2019, section 5: IMM-consistency implies C11/RC11
             consistency for the fragment with direct IMM counterparts).

  The translation is a RELATION, not a graph function: the IMM execution may carry additional
  dependency and fence events. Its structural fields are the compiler data (internal context,
  control dependency after a relaxed read, acquire/release annotations, SC fences); no order is
  assumed. Happens-before, coherence and atomicity are shared with Core.Speicher, so the SC part
  of the translation is carried by two pieces of compiler data: SC fences become IMM SC fences,
  and source `pscBasis` (seq_cst accesses and their surrounding fences) becomes IMM `ar`.
  From those data `psc_in_ar` is derived, not assumed. Coherence (`hb;eco?` irreflexive) is a
  SHARED axiom of IMM (Definition 3.11 of the paper) and RC11, not an RC11 premise imported into
  IMM: `imm_to_rc11` discharges the SC and no-thin-air clauses from `acyclic(ar)` and leaves the
  shared coherence clause as the paper leaves it. `Imm/PaperAxiome.lean` records the finding that
  replacing that shared axiom by `acyclic(po|loc ∪ rf ∪ co ∪ fr)` would make the theorem false.
  -/
module

public import Core.Speicher.Litmus.Imm.Relationen

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

variable {E Ort Wert : Type} (G : Graph E Ort Wert) (I : immZusatz E)

/-- **The RC11-to-IMM translation at the event level.** All fields are facts the compiler
    establishes about the target's extra relations; none of them asserts an ordering between
    source events. The last field carries RC11's SC condition into IMM's `ar`. -/
structure ImmZuRC11 : Prop where
  gleich_refl : ∀ a, I.gleich a a
  gleich_symm : ∀ {a b}, I.gleich a b → I.gleich b a
  gleich_trans : ∀ {a b c}, I.gleich a b → I.gleich b c → I.gleich a c
  gleich_po : ∀ a b, I.gleich a b → a = b ∨ G.po a b ∨ G.po b a
  rf_intern_po : ∀ {a b}, G.rf a b → I.gleich a b → G.po a b
  akq : ∀ a, G.liest a → (G.modus a).stark → I.akquire a
  frg : ∀ a, G.schreibt a → (G.modus a).stark → I.freigabe a
  ctrl : ∀ a b, G.po a b → G.liest a → G.schreibt b → ¬ (G.modus a).stark → I.ctrl a b
  scZaun : ∀ a, G.istSCZaun a → I.scFence a
  /-- The `seq_cst`-access encoding: source `pscBasis` (the SC accesses and the fences around
      them) is carried into IMM's `ar`. The graph has no inserted fence events, so this is the
      compiler datum that replaces them. -/
  scBasisInAr : ∀ a b, G.pscBasis a b → G.immAr I a b

variable {G I}

namespace ImmZuRC11

/-- Every source `psc` edge is IMM `ar`. The `pscBasis` branch is carried by the seq_cst-access
    encoding of the translation, the `pscZaun` branch by its SC-fence encoding: an SC fence at
    either end of the paper's `hb ; eco? ; hb` path is IMM's `psc`, hence IMM's `ar`. -/
theorem psc_in_ar (L : ImmZuRC11 G I) {a b : E} (h : G.psc a b) : G.immAr I a b := by
  rcases h with hbasis | hzaun
  · exact L.scBasisInAr a b hbasis
  · rcases hzaun with ⟨hza, hzb, hrest⟩
    exact immAr_von_psc ⟨L.scZaun a hza, L.scZaun b hzb, hrest⟩

/-- A program-order path from a read to a write is an `ar` step: an acquire read or a release
    write orders it through `bob`, and a plain read controls the later store through `ppo`. -/
theorem ar_von_po_lesen_schreiben (L : ImmZuRC11 G I) {a b : E}
    (hpo : G.po a b) (hl : G.liest a) (hs : G.schreibt b) : G.immAr I a b := by
  by_cases hst : (G.modus a).stark
  · exact immAr_von_bob (immBob_von_akq (L.akq a hl hst) hpo)
  · by_cases hstw : (G.modus b).stark
    · exact immAr_von_bob (immBob_von_frg hpo (L.frg b hs hstw))
    · exact immAr_von_ppo (immPpo_von_ctrl hl hs (L.ctrl a b hpo hl hs hst))

/-- A `po ∪ rf` step is an `ar` step or plain program order. -/
theorem porf_schritt_ar_oder_po (L : ImmZuRC11 G I) {a b : E} (h : G.porf a b) :
    G.immAr I a b ∨ G.po a b := by
  rcases h with hpo | hrf
  · exact Or.inr hpo
  · by_cases hg : I.gleich a b
    · exact Or.inr (L.rf_intern_po hrf hg)
    · exact Or.inl (immAr_von_rfe ⟨hrf, hg⟩)

/-- A `po ∪ rf` path that starts at a read reaches a later write through an `ar` path. -/
theorem porf_pfad_ar_bis_schreiber (L : ImmZuRC11 G I) (hw : G.Wohlgeformt) {a b : E}
    (h : Relation.TransGen G.porf a b) (hl : G.liest a) :
    ∀ c, G.schreibt c → (c = b ∨ G.po b c) → Relation.TransGen (G.immAr I) a c := by
  induction h with
  | single hstep =>
      rename_i b'
      intro c hsc hc
      rcases hstep with hpo | hrf
      · have hpoac : G.po a c := by
          rcases hc with rfl | hbc
          · exact hpo
          · exact hw.po_trans _ _ _ hpo hbc
        exact .single (L.ar_von_po_lesen_schreiben hpoac hl hsc)
      · by_cases hg : I.gleich a b'
        · have hpoab : G.po a b' := L.rf_intern_po hrf hg
          rcases hc with rfl | hbc
          · exact .single (L.ar_von_po_lesen_schreiben hpoab hl hsc)
          · exact .single (L.ar_von_po_lesen_schreiben (hw.po_trans _ _ _ hpoab hbc) hl hsc)
        · have harab : G.immAr I a b' := immAr_von_rfe ⟨hrf, hg⟩
          rcases hc with rfl | hbc
          · exact .single harab
          · exact Relation.TransGen.tail (.single harab)
              (L.ar_von_po_lesen_schreiben hbc (hw.rf_liest _ _ hrf) hsc)
  | tail hprev hstep ih =>
      rename_i m b'
      intro c hsc hc
      rcases hstep with hpo' | hrf'
      · have hmc : c = m ∨ G.po m c := by
          rcases hc with rfl | hbc
          · exact Or.inr hpo'
          · exact Or.inr (hw.po_trans _ _ _ hpo' hbc)
        exact ih c hsc hmc
      · by_cases hg : I.gleich m b'
        · have hpomb : G.po m b' := L.rf_intern_po hrf' hg
          have hmc : c = m ∨ G.po m c := by
            rcases hc with rfl | hbc
            · exact Or.inr hpomb
            · exact Or.inr (hw.po_trans _ _ _ hpomb hbc)
          exact ih c hsc hmc
        · have harab : G.immAr I m b' := immAr_von_rfe ⟨hrf', hg⟩
          have haram : Relation.TransGen (G.immAr I) a m :=
            ih m (hw.rf_schreibt _ _ hrf') (Or.inl rfl)
          rcases hc with rfl | hbc
          · exact Relation.TransGen.tail haram harab
          · exact Relation.TransGen.tail (Relation.TransGen.tail haram harab)
              (L.ar_von_po_lesen_schreiben hbc (hw.rf_liest _ _ hrf') hsc)

/-- A `po ∪ rf` path either contains an external reads-from step with its surrounding paths, or
    is a program-order path. -/
theorem pfad_extern_rf_oder_po (L : ImmZuRC11 G I) {a b : E}
    (h : Relation.TransGen G.porf a b) :
    (∃ u v, G.rf u v ∧ ¬ I.gleich u v ∧
      (u = a ∨ Relation.TransGen G.porf a u) ∧ (v = b ∨ Relation.TransGen G.porf v b)) ∨
      Relation.TransGen G.po a b := by
  induction h with
  | single hstep =>
      rename_i b'
      rcases hstep with hpo | hrf
      · exact Or.inr (.single hpo)
      · by_cases hg : I.gleich a b'
        · exact Or.inr (.single (L.rf_intern_po hrf hg))
        · exact Or.inl ⟨a, b', hrf, hg, Or.inl rfl, Or.inl rfl⟩
  | tail hprev hstep ih =>
      rename_i m b'
      rcases ih with ⟨u, v, hrf, hne, hprä, hsuf⟩ | hpo
      · refine Or.inl ⟨u, v, hrf, hne, hprä, ?_⟩
        rcases hsuf with rfl | hsuf
        · exact Or.inr (.single hstep)
        · exact Or.inr (Relation.TransGen.trans hsuf (.single hstep))
      · rcases hstep with hpo' | hrf'
        · exact Or.inr (Relation.TransGen.trans hpo (.single hpo'))
        · by_cases hg : I.gleich m b'
          · exact Or.inr (Relation.TransGen.trans hpo (.single (L.rf_intern_po hrf' hg)))
          · exact Or.inl ⟨m, b', hrf', hg,
              Or.inr (transGen_mono (r := G.po) (s := G.porf) (fun _ _ h => Or.inl h) hpo),
              Or.inl rfl⟩

/-- An external reads-from edge whose target reaches its source closes an `ar` cycle. -/
theorem extern_rf_zyklus_falsch (L : ImmZuRC11 G I) (hk : ImmKonsistent G I) {x y : E}
    (hrf : G.rf x y) (hne : ¬ I.gleich x y) (hzyklus : Relation.TransGen G.porf y x) : False := by
  have hxy : G.immAr I x y := immAr_von_rfe ⟨hrf, hne⟩
  have hyx : Relation.TransGen (G.immAr I) y x :=
    L.porf_pfad_ar_bis_schreiber hk.wf hzyklus (hk.wf.rf_liest _ _ hrf) x
      (hk.wf.rf_schreibt _ _ hrf) (Or.inl rfl)
  exact hk.ar x (Relation.TransGen.trans (.single hxy) hyx)

/-- **No thin air over the translation.** `po ∪ rf` is acyclic. -/
theorem ohneLB (L : ImmZuRC11 G I) (hk : ImmKonsistent G I) : Azyklisch G.porf := by
  intro a hcyc
  have hhatrf : (∃ x y, G.rf x y ∧ Relation.TransGen G.porf y x) ∨
      Relation.TransGen G.po a a := by
    rcases L.pfad_extern_rf_oder_po hcyc with ⟨u, v, hrf, hne, hprä, hsuf⟩ | hpo
    · refine Or.inl ⟨u, v, hrf, ?_⟩
      rcases hsuf with rfl | hsuf
      · rcases hprä with rfl | hprä
        · exact hcyc
        · exact hprä
      · rcases hprä with rfl | hprä
        · exact hsuf
        · exact Relation.TransGen.trans hsuf hprä
    · exact Or.inr hpo
  rcases hhatrf with ⟨x, y, hrf, hyx⟩ | hpo
  · by_cases hg : I.gleich x y
    · have hpoxy : G.po x y := L.rf_intern_po hrf hg
      rcases L.pfad_extern_rf_oder_po hyx with ⟨u, v, hrf', hne, hprä, hsuf⟩ | hpo'
      · have hpfad_v_u : Relation.TransGen G.porf v u := by
          rcases hsuf with rfl | hsuf
          · rcases hprä with rfl | hprä
            · exact .single (Or.inl hpoxy)
            · exact Relation.TransGen.trans (.single (Or.inl hpoxy)) hprä
          · rcases hprä with rfl | hprä
            · exact Relation.TransGen.trans hsuf (.single (Or.inl hpoxy))
            · exact Relation.TransGen.trans hsuf
                (Relation.TransGen.trans (.single (Or.inl hpoxy)) hprä)
        exact L.extern_rf_zyklus_falsch hk hrf' hne hpfad_v_u
      · exact hk.wf.po_irrefl x (transGen_von_trans hk.wf.po_trans
          (Relation.TransGen.trans (.single hpoxy) hpo'))
    · exact L.extern_rf_zyklus_falsch hk hrf hg hyx
  · exact hk.wf.po_irrefl a (transGen_von_trans hk.wf.po_trans hpo)

end ImmZuRC11

/-- **IMM-consistency implies RC11-consistency** (paper section 5, Theorem 1). Coherence is a
    shared axiom of the two models (Definition 3.11 and section 5 of the paper); atomicity and
    happens-before irreflexivity are carried by IMM consistency. The content of this direction is
    the SC condition, carried by the derived `ImmZuRC11.psc_in_ar` from the seq_cst and SC-fence
    encoding data, and no thin air, proved from `acyclic(ar)` by `ohneLB`. -/
def ImmToRC11Aussage : Prop :=
  ∀ (E Ort Wert : Type) (G : Graph E Ort Wert) (I : immZusatz E),
    ImmKonsistent G I → ImmZuRC11 G I → G.Konsistent

theorem imm_to_rc11 : ImmToRC11Aussage := by
  intro E Ort Wert G I hk L
  refine ⟨hk.wf, hk.hb_irrefl, hk.kohaerent, hk.atomar, ?_, L.ohneLB hk, hk.liest_vorher⟩
  exact azyklisch_abbild (fun x : E => x) (fun _ _ h => L.psc_in_ar h) hk.ar

end Graph

end Gabbro.Core.Speicher
