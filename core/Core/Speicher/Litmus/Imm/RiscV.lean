/-
  File:      core/Core/Speicher/Litmus/Imm/RiscV.lean
  Subject:   THE RVWMO HARDWARE SIDE of the IMM chain. The IMM event facts of an RVWMO execution
             are read off the row's `Welt`; the external `ar` components land in the row's model
             relation and acyclicity reduces to the row's axiom. The remaining components and the
             `hb`/`eco` transfer are named at the end of the file.
 -/
module

public import Core.Speicher.Litmus.Imm.RC11
public import Core.Speicher.Einbettung
public import Core.Katalog.Rows.RiscV.Modell
public import Core.Katalog.Rows.RiscV.Beweise

@[expose] public section

namespace Gabbro.Core.Speicher

open Gabbro.Core.Katalog.Rows.RiscV

namespace Graph

variable {E Ort Wert : Type} (G : Graph E Ort Wert) (W : Welt E)

/-- The IMM event facts of an RVWMO execution. Hart identity is context, the row's syntactic
    dependencies are IMM's dependencies, acquire/release are the row's annotations, an `rwrw`
    fence is the SC fence, and an AMO is a strong write. -/
def rvwmoImmZusatz : immZusatz E where
  gleich := fun a b => W.hart a = W.hart b
  addr := W.addrDep
  data := W.dataDep
  ctrl := fun a b => W.ctrlDep a b ∧ G.schreibt b
  casdep := fun _ _ => False
  exklusiv := fun a => G.istRmw a
  freigabe := fun a => G.schreibt a ∧ ((G.modus a) = .ra ∨ (G.modus a) = .sc)
  akquire := fun a => G.liest a ∧ ((G.modus a) = .ra ∨ (G.modus a) = .sc)
  scFence := fun a => W.fence a = .rwrw
  stark := fun a => G.istRmw a ∧ G.schreibt a

namespace rvwmoImm

/-- External reads-from of IMM is the row's `rfe`, hence a model step. -/
theorem rfe_in_modell {a b : E} (h : G.immRfe (G.rvwmoImmZusatz W) a b) :
    modellSchritt G W a b := by
  exact Or.inr (Or.inl ⟨h.1, h.2⟩)

/-- External modification order of IMM is the row's `coe`, hence a model step. -/
theorem coe_in_modell {a b : E} (h : G.immCoe (G.rvwmoImmZusatz W) a b) :
    modellSchritt G W a b := by
  exact Or.inl h.1

/-- External from-read of IMM is the row's `fre`, hence a model step. -/
theorem fre_in_modell {a b : E} (h : G.immFre (G.rvwmoImmZusatz W) a b) :
    modellSchritt G W a b := by
  exact Or.inr (Or.inr (Or.inl h.1))

/-- **Acyclicity reduction.** If every IMM `ar` step is a model step, the row's model axiom gives
    acyclicity of `ar`. -/
theorem ar_azyklisch_von_modell (hk : RvwmoKonsistent G W)
    (hall : ∀ a b, G.immAr (G.rvwmoImmZusatz W) a b → modellSchritt G W a b) :
    Azyklisch (G.immAr (G.rvwmoImmZusatz W)) :=
  azyklisch_mono hall hk.2.2.1

/-- `rf`-completeness is the completeness predicate already carried by the run. -/
theorem rf_vollstaendig_von_vollstaendig (hv : G.Vollstaendig) :
    ∀ r, G.liest r → ∃ w, G.rf w r := hv

/-- A write never reads from itself: a single `rf` edge is a coherence cycle. -/
theorem rfIrrefl (hk : RvwmoKonsistent G W) (a : E) : ¬ G.rf a a := by
  intro h
  exact hk.2.1 a (Relation.TransGen.single (Or.inr (Or.inl h)))

/-- An update writes, so modification order is total between its source and itself. -/
private theorem rmwSchreibt (u : E) (hu : G.istRmw u) : G.schreibt u := by
  unfold Graph.schreibt
  unfold Graph.istRmw at hu
  rw [hu]
  trivial

/-- The write an update reads precedes the update in modification order. A `mo` edge the other
    way closes the coherence cycle `u ->mo w ->rf u`. -/
theorem liestVorherVonModell (hk : RvwmoKonsistent G W) {w u : E}
    (hrf : G.rf w u) (hu : G.istRmw u) : G.mo w u := by
  have hw : G.schreibt w := hk.1.rf_schreibt w u hrf
  have hu' : G.schreibt u := rmwSchreibt G u hu
  have ho : G.ort w = G.ort u := hk.1.rf_ort w u hrf
  have hne : w ≠ u := by
    intro he
    exact rfIrrefl G W hk u (by simpa only [he] using hrf)
  rcases hk.1.mo_total w u hw hu' ho hne with hmo | hmo
  · exact hmo
  · exfalso
    exact hk.2.1 u (Relation.TransGen.tail
      (Relation.TransGen.single (Or.inl hmo)) (Or.inr (Or.inl hrf)))

/-- No write sits strictly between the source of an update and the update. The from-read edge
    `u ->rb w'` followed by `w' ->mo u` closes a coherence cycle. -/
theorem atomarVonModell (hk : RvwmoKonsistent G W) {w u w' : E}
    (hrf : G.rf w u) (_hu : G.istRmw u) (hmo : G.mo w w') : ¬ G.mo w' u := by
  intro hmo'
  have hne : u ≠ w' := by
    intro he
    exact hk.1.mo_irrefl w' (by simpa only [he] using hmo')
  have hrb : G.rb u w' := ⟨w, hrf, hmo, hne⟩
  exact hk.2.1 u (Relation.TransGen.tail
    (Relation.TransGen.single (Or.inr (Or.inr (Or.inl hrb)))) (Or.inl hmo'))

/-- The four IMM clauses that RVWMO discharges directly: shape, completeness, RMW atomicity and
    the source-before-update clause. Happens-before coherence and `ar` are the remaining ones. -/
theorem rvwmoToImmBasis (hk : RvwmoKonsistent G W) (hv : G.Vollstaendig) :
    G.Wohlgeformt ∧ (∀ r, G.liest r → ∃ w, G.rf w r) ∧
      (∀ w u w', G.rf w u → G.istRmw u → G.mo w w' → ¬ G.mo w' u) ∧
      (∀ w u, G.rf w u → G.istRmw u → G.mo w u) := by
  refine ⟨hk.1, hv, ?_, ?_⟩
  · intro w u w' hrf hu hmo
    exact atomarVonModell G W hk hrf hu hmo
  · intro w u hrf hu
    exact liestVorherVonModell G W hk hrf hu

/-- An ordered-before step of the form `po ; [Wrel]` with a memory event on the left is rule 6. -/
theorem bobFreigabeInModell {a b : E} (hmema : mem G W a) (hpo : G.po a b)
    (hfrg : G.schreibt b ∧ ((G.modus b) = .ra ∨ (G.modus b) = .sc)) :
    modellSchritt G W a b := by
  exact schritt_ppo (ppoVonFreigabe hmema hpo hfrg)

/-- An ordered-before step of the form `[Racq] ; po` with a memory event on the right is rule 5. -/
theorem bobAkquireInModell {a b : E}
    (hakq : G.liest a ∧ ((G.modus a) = .ra ∨ (G.modus a) = .sc))
    (hpo : G.po a b) (hmemb : mem G W b) : modellSchritt G W a b := by
  exact schritt_ppo (ppoVonErwerb hakq hpo hmemb)

/-- A release write ordered before a later write at the same location is rule 1. -/
theorem bobFreigabePoLocInModell {a b : E}
    (hfrg : G.schreibt a ∧ ((G.modus a) = .ra ∨ (G.modus a) = .sc))
    (hpol : poLoc G W a b) (hb : G.schreibt b) : modellSchritt G W a b := by
  exact schritt_ppo (by
    simp only [ppo]
    exact Or.inl ⟨Or.inr hfrg.1, hpol, hb⟩)

/-- A control dependency into a later store is rule 11. -/
theorem ppoCtrlInModell {a b : E} (hmema : mem G W a)
    (hctrl : W.ctrlDep a b ∧ G.schreibt b) : modellSchritt G W a b := by
  exact schritt_ppo (by
    simp only [ppo]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨hmema, hctrl.1, hctrl.2⟩)))))))))))

/-- An IMM single dependency step is a row dependency step. The IMM step is `data ∪ ctrl ∪
    addr;po? ∪ casdep ∪ [R_ex];po`; under the row pullback `casdep` is empty and the remaining four
    clauses are exactly the row's `depsSchritt`. -/
theorem immDepsInDeps {a b : E} (h : G.immDepsSchritt (G.rvwmoImmZusatz W) a b) :
    depsSchritt G W a b := by
  rcases h with h | h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl (by simpa only [rvwmoImmZusatz, schreibe] using h)))
  · exact Or.inl h
  · exact False.elim h
  · exact Or.inr (Or.inr (Or.inr h))

/-- A transitive dependency chain from a load to a store is rule 14. -/
theorem ppoVonDepsKette {a b : E} (hl : G.liest a) (hk : depsKette G W a b) (hb : G.schreibt b) :
    ppo G W a b := by
  simp only [ppo, ppo14]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, hk, hb⟩))))))))))))

/-- An IMM dependency chain that ends in a write is a model step: every dependency step is a row
    step, the chain is a row chain, and rule 14 orders its endpoints. -/
theorem immDepsKetteInModell {a b : E} (hl : G.liest a)
    (hk : Relation.TransGen (G.immDepsSchritt (G.rvwmoImmZusatz W)) a b) (hb : G.schreibt b) :
    modellSchritt G W a b :=
  schritt_ppo (ppoVonDepsKette G W hl (transGen_mono (fun _ _ h => immDepsInDeps G W h) hk) hb)

/-- The SC base between two events lies in happens-before or in extended coherence. -/
theorem scbInHbOderEco {c d : E} (h : G.scb c d) : G.hb c d ∨ G.eco c d := by
  rcases h with hpo | hmid | hhb | hmo | hrb
  · exact Or.inl (Relation.TransGen.single (Or.inl hpo))
  · rcases hmid with ⟨x, y, hcx, _, hxy, hyd, _⟩
    exact Or.inl (Relation.TransGen.trans
      (Relation.TransGen.trans (Relation.TransGen.single (Or.inl hcx)) hxy)
      (Relation.TransGen.single (Or.inl hyd)))
  · exact Or.inl hhb.1
  · exact Or.inr (G.eco_von_mo hmo)
  · exact Or.inr (G.eco_von_rb hrb)

/-- An SC-base link strictly between two SC fences becomes IMM `psc`, hence IMM `ar`, when all
    fences are full barriers. This is the SC-fence part of `ImmZuRC11.scBasisInAr`; the SC-access
    branch needs the lowering of an SC access to a fence-plus-annotation pair. -/
theorem scBasisInArVonZaunen (hfb : ∀ f, G.istZaun f → W.fence f = .rwrw)
    {a b c d : E} (hcd : G.scb c d) (hac : G.hb a c) (hdb : G.hb d b)
    (hza : G.istSCZaun a) (hzb : G.istSCZaun b) :
    G.immAr (G.rvwmoImmZusatz W) a b := by
  apply immAr_von_psc
  refine ⟨hfb a hza.1, hfb b hzb.1, ?_⟩
  rcases scbInHbOderEco G hcd with hhb | heco
  · exact Or.inl (Relation.TransGen.trans hac (Relation.TransGen.trans hhb hdb))
  · exact Or.inr ⟨c, d, hac, heco, hdb⟩

/-- When every fence of the execution is the full barrier `rwrw`, an IMM fence-mediated barrier
    contracts to one rule-4 step. The cheap lowering inserts only `rwrw` fences, so its target
    satisfies the premise. -/
theorem immBobZaunPfadInModell (hfb : ∀ f, G.istZaun f → W.fence f = .rwrw)
    {a f b : E} (h₁ : G.po a f) (hz : G.istZaun f) (h₂ : G.po f b)
    (ha : mem G W a) (hb : mem G W b) : Relation.TransGen (modellSchritt G W) a b :=
  Relation.TransGen.single (schritt_ppo (ppoVonZaunRwrw (hfb f hz) h₁ h₂ ha hb))

/-- An IMM strong write ordered before a later write at the same location is rule 1. The
    different-location branch is the remaining strong-RMW gap: rule 1 needs `poLoc`. -/
theorem starkPoLocInModell {a b : E}
    (hst : (G.rvwmoImmZusatz W).stark a) (hpo : G.po a b)
    (hort : G.ort a = G.ort b) (hb : G.schreibt b) : modellSchritt G W a b := by
  exact schritt_ppo (by
    simp only [ppo, ppo1, rvwmoImmZusatz, mem, schreibe, poLoc]
    exact Or.inl ⟨Or.inr hst.2, ⟨hpo, hort⟩, hb⟩)

/-- An IMM detour is a reads-from edge composed with a coherence-order edge; both are model steps,
    so the detour is a model path. Acyclicity then rules out an `ar` cycle through a detour. -/
theorem detour_in_modell_pfad {a b : E}
    (h : G.immDetour (G.rvwmoImmZusatz W) a b) :
    Relation.TransGen (modellSchritt G W) a b := by
  obtain ⟨_, w, hcoe, hrfe⟩ := h
  exact Relation.TransGen.trans
    (Relation.TransGen.single (coe_in_modell G W hcoe))
    (Relation.TransGen.single (rfe_in_modell G W hrfe))

/-- An IMM `ar` path whose steps are each a model *path* is a model path. This is the form in which
    `detour` and the `sw` core enter the acyclicity reduction; a single-step inclusion is too
    strong for them. -/
theorem ar_pfad_in_modell_pfad
    (hall : ∀ a b, G.immAr (G.rvwmoImmZusatz W) a b →
      Relation.TransGen (modellSchritt G W) a b)
    {a b : E} (h : Relation.TransGen (G.immAr (G.rvwmoImmZusatz W)) a b) :
    Relation.TransGen (modellSchritt G W) a b := by
  induction h with
  | single hs => exact hall _ _ hs
  | tail _ hs ih => exact Relation.TransGen.trans ih (hall _ _ hs)

end rvwmoImm

end Graph

end Gabbro.Core.Speicher

/-
  OPEN STEP (`rvwmo_to_imm`). The basis clauses are proved above: `rvwmoToImmBasis` discharges
  shape, `rf`-completeness, RMW atomicity and source-before-update from RVWMO's coherence axiom;
  `rfe_in_modell`, `coe_in_modell`, `fre_in_modell`, `detour_in_modell_pfad` and the single-step
  `bob`/`ppo` inclusions discharge the external edges of `ar`. The work against the authoritative
  RVWMO specification added rule 14 (transitive dependency chains) to `Modell.lean` and tightened
  rules 12/13 to require the intervening instruction in program order. The remaining obligations:

  (1) `hb_irrefl` and `kohaerent`. A shortest `hb`-path alternates maximal `po` runs and `sw`
      steps. Each maximal `po` run bounded by `sw` runs from an acquire read to a release write,
      so `po` transitivity compresses it to one `ppo5`/`ppo6` model step; each `sw` core is a
      `kohaerenzSchritt` path (`rs` is `po-loc | rf | mo`, its `rf` is `rf`). An `hb;eco` cycle
      therefore alternates model steps and coherence paths. The missing lemma is the analogue of
      `Katalog/Rows/RiscV/Lowering/Kette.lean`'s `kettenZustandZyklusFalsch` with `ab = id` over
      this restricted alternation: global `Azyklisch (modellSchritt ∪ kohaerenzSchritt)` is false
      (a `po-loc ; ppo9` cycle on two relaxed loads of one write with a backwards `addrDep`
      satisfies both RVWMO axioms), so no union-acyclicity argument applies. Sketch: take a
      shortest alternation, collapse maximal runs of one kind, and split on the first coherence
      step that is internal (`rfi`/`coi`/`po-loc`): with `po` transitivity it forces a `po-loc`
      cycle in `kohaerenzSchritt`, otherwise all coherence edges are external and the cycle lies
      in `modellSchritt`, contradicting `hk.2.2.1`.

  (2) `immAr`'s `immBob` fence clauses read `G.istZaun`, while rule 4 needs a blessed encoding.
      Under the premise that every fence is the full barrier `rwrw` -- which the cheap lowering's
      target satisfies -- `immBobZaunPfadInModell` contracts a fence-mediated barrier to one rule-4
      step. Without that premise an arbitrary fence variant gives an IMM barrier with no RVWMO
      order: the IMM `[F]` counts every fence, the source orders only the predecessor/successor
      pairs of the chosen encoding.

  (3) `immPpo` is `[R];(deps ∪ rfi)+;[W]`. With rule 14, `immDepsInDeps` and
      `immDepsKetteInModell` discharge dependency chains ending in a write. The `immRfi` steps of a
      mixed chain are coherence steps (`rf`), so such a chain is an alternating model/coherence
      path handled by (1) rather than by a single model step.

  (4) `immAr`'s strong-RMW clause `stark a ∧ po a b ∧ schreibt b`: `starkPoLocInModell` discharges
      the same-location case by rule 1; a strong write followed by a write at another location has
      no rule (rule 1 requires `poLoc`) and needs the source's strong-write ordering as a premise.
      `immPsc` needs the `hb` transfer of (1). For `ImmZuRC11.scBasisInAr`,
      `scBasisInArVonZaunen` carries the SC-fence branch into IMM `ar` under full-barrier fences;
      the SC-access branch needs the lowering of an SC access to a fence-plus-annotation pair.
-/
