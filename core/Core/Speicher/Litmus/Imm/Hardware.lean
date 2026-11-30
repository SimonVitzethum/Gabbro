/-
  File:      core/Core/Speicher/Litmus/Imm/Hardware.lean
  Subject:   THE HARDWARE SIDE of the IMM chain, x86-TSO part. With the IMM facts instantiated as
             the TSO facts (context identity, dependencies over-approximated by program order),
             every relation of IMM's `ar` except the SC-fence clause lies in x86-TSO's global
             happens-before; hence `ar` is acyclic given that clause. The precise missing step and
             the corresponding AArch64/RVWMO analysis are recorded at the end of the file.

  Source: Podkopaev/Lahav/Vafeiadis (POPL 2019), section 4; Owens/Sarkar/Sewell (TPHOLs 2009) for
  the TSO row. Divergence: IMM reads syntactic dependencies, which the TSO row does not carry; the
  over-approximation `deps = po` is sound because TSO preserves every read-to-write program-order
  pair regardless of its dependency.
 -/
module

public import Core.Speicher.Litmus.Imm.RC11
public import Core.Speicher.Litmus.Lowering.X86Tso.Beziehung

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

variable {E Ort Wert : Type} (G : Graph E Ort Wert)

/-- The IMM facts of an x86-TSO execution: context identity, dependencies over-approximated by
    program order, release/acquire strength from the RC11 modes, and MFENCE as the SC fence. -/
def tsoImmZusatz : immZusatz E where
  gleich := G.gleicherKontext
  addr := G.po
  data := G.po
  ctrl := G.po
  casdep := G.po
  exklusiv := G.istRmw
  freigabe := fun a => G.schreibt a ∧ (G.modus a).stark
  akquire := fun a => G.liest a ∧ (G.modus a).stark
  scFence := G.istSCZaun
  stark := fun _ => False

variable {G}

/-- External reads-from of IMM is external reads-from of TSO. -/
theorem tso_immRfe {a b : E} (h : G.immRfe (G.tsoImmZusatz) a b) : G.rfe a b := h

/-- External coherence of IMM is external coherence of TSO. -/
theorem tso_immCoe {a b : E} (h : G.immCoe (G.tsoImmZusatz) a b) : G.coe a b := h

/-- External from-read of IMM is external from-read of TSO. -/
theorem tso_immFre {a b : E} (h : G.immFre (G.tsoImmZusatz) a b) : G.fre a b := h

/-- An internal reads-from edge follows program order: the backwards case contradicts coherence
    and the equal case contradicts atomicity. -/
theorem tso_immRfi_po (hk : G.XtsoKonsistent) {a b : E} (h : G.immRfi (G.tsoImmZusatz) a b) :
    G.po a b := by
  rcases h.2 with heq | hp | hp
  · subst b
    have hs : G.schreibt a := hk.wf.rf_schreibt _ _ h.1
    have hl : G.liest a := hk.wf.rf_liest _ _ h.1
    have hu : G.istRmw a := G.xtso_istRmw_von_schreibt_liest hs hl
    exact False.elim (hk.wf.mo_irrefl a (hk.liest_vorher a a h.1 hu))
  · exact hp
  · have ho : G.ort b = G.ort a := (hk.wf.rf_ort _ _ h.1).symm
    exact False.elim (hk.kohaerent b a hp ho (G.eco_von_rf h.1))

/-- One dependency step of the TSO instance is program order. -/
theorem tso_immDeps_po (hw : G.Wohlgeformt) {a b : E}
    (h : G.immDepsSchritt (G.tsoImmZusatz) a b) : G.po a b := by
  rcases h with hd | hd | hd | hd | hd
  · exact hd
  · exact hd
  · obtain ⟨x, hax, hxb⟩ := hd
    rcases hxb with rfl | hxb
    · exact hax
    · exact hw.po_trans _ _ _ hax hxb
  · exact hd
  · exact hd.2

/-- Preserved program order of the TSO instance is global happens-before. -/
theorem tso_immPpo_ghb (hk : G.XtsoKonsistent) {a b : E}
    (h : G.immPpo (G.tsoImmZusatz) a b) : G.ghb a b := by
  have hstep : ∀ x y : E, G.immPpoSchritt (G.tsoImmZusatz) x y → G.po x y := by
    intro x y hs
    rcases hs with ⟨_, hd | hrf⟩
    · exact tso_immDeps_po hk.wf hd
    · exact tso_immRfi_po hk hrf
  have hpo : G.po a b := transGen_von_trans hk.wf.po_trans (transGen_mono hstep h.1)
  obtain ⟨_, hfirst⟩ := transGen_kopf h.1
  have hla : G.liest a := hfirst.1
  by_cases hsa : G.schreibt a
  · have hu : G.istRmw a := G.xtso_istRmw_von_schreibt_liest hsa hla
    exact G.ghb_von_ppo (G.ppo_von_po hpo (Or.inr (Or.inl hu)))
  · exact G.ghb_von_ppo (G.ppo_von_po hpo (Or.inl (fun hh => hsa hh.1)))

/-- Barrier order of the TSO instance is preserved program order. -/
theorem tso_immBob_ppo (hk : G.XtsoKonsistent) {a b : E}
    (h : G.immBob (G.tsoImmZusatz) a b) : G.ppo a b := by
  rcases h with h | h | h | h | h
  · have hs : G.schreibt b := h.2.1
    by_cases hl : G.liest b
    · have hu : G.istRmw b := G.xtso_istRmw_von_schreibt_liest hs hl
      exact G.ppo_von_po h.1 (Or.inr (Or.inr hu))
    · exact G.ppo_von_po h.1 (Or.inl (fun hh => hl hh.2))
  · have hl : G.liest a := h.1.1
    by_cases hs : G.schreibt a
    · have hu : G.istRmw a := G.xtso_istRmw_von_schreibt_liest hs hl
      exact G.ppo_von_po h.2 (Or.inr (Or.inl hu))
    · exact G.ppo_von_po h.2 (Or.inl (fun hh => hs hh.1))
  · exact G.ppo_vor_barriere h.1 (Or.inl h.2)
  · exact G.ppo_nach_barriere h.2 (Or.inl h.1)
  · by_cases hbrmw : G.istRmw b
    · exact G.ppo_vor_barriere h.2.1.1 (Or.inr hbrmw)
    · exact G.ppo_von_po h.2.1.1 (Or.inl (fun hh =>
        hbrmw (G.xtso_istRmw_von_schreibt_liest h.2.2 hh.2)))

/-- A detour is already the composition of an external coherence edge and an external reads-from
    edge, both of which TSO orders. -/
theorem tso_immDetour_ghb (hk : G.XtsoKonsistent) {a b : E}
    (h : G.immDetour (G.tsoImmZusatz) a b) : G.ghb a b := by
  obtain ⟨w, hcoe, hrfe⟩ := h.2
  exact G.ghb_trans (G.ghb_von_coe (tso_immCoe hcoe)) (G.ghb_von_rfe (tso_immRfe hrfe))

/-- **The TSO hardware-side inclusion.** All `ar` clauses but the SC-fence clause are in global
    happens-before; the last clause is the parameter `hpsc`. -/
theorem tso_immAr_in_ghb (hk : G.XtsoKonsistent)
    (hpsc : ∀ a b : E, G.immPsc (G.tsoImmZusatz) a b → G.ghb a b) {a b : E}
    (h : G.immAr (G.tsoImmZusatz) a b) : G.ghb a b := by
  rcases h with hrfe | hbob | hppo | hdet | hpsc' | hst
  · exact G.ghb_von_rfe (tso_immRfe hrfe)
  · exact G.ghb_von_ppo (tso_immBob_ppo hk hbob)
  · exact tso_immPpo_ghb hk hppo
  · exact tso_immDetour_ghb hk hdet
  · exact hpsc a b hpsc'
  · exact False.elim hst.1

/-- The IMM acyclicity axiom over a TSO execution. -/
theorem tso_immAr_azyklisch (hk : G.XtsoKonsistent)
    (hpsc : ∀ a b : E, G.immPsc (G.tsoImmZusatz) a b → G.ghb a b) :
    Azyklisch (G.immAr (G.tsoImmZusatz)) :=
  azyklisch_mono (fun a b h => tso_immAr_in_ghb hk hpsc h) hk.ghb

end Graph

end Gabbro.Core.Speicher

/-
  OPEN STEP (hardware side). To obtain `tso_to_imm : XtsoKonsistent → ImmKonsistent` from the
  theorem above, three clauses of `ImmKonsistent` still have to be transferred: `rf`-completeness
  (not a field of `XtsoKonsistent`; it comes from the run that produced the graph), and the
  coherence/atomicity clauses carried by `hb` and `eco`. The transfer of `hb` cannot be a plain
  inclusion: TSO does not preserve a write-to-read program-order pair across locations, while IMM's
  `ar` does not contain plain program order either; a `hb` cycle has to be contracted at its
  synchronisation points exactly as in `LowerAArch64.Fragment` (the mixed `ob`/internal cycle).
  For AArch64 the same contraction needs the dependency/`detour` cases of the paper's section 4.2
  on top of `a64ob`; for RVWMO it needs the `po|loc`-only shape of `ppo` proved in
  `Katalog/Rows/RiscV/Modell.lean`. These three transfers are the remaining step (3) of the brief.
-/
