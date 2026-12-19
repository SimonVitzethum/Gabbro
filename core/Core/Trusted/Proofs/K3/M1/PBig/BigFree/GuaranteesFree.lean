module

public import Core.Trusted.Proofs.K3.M1.PBig.BigFree.RaceFree
public import Core.Trusted.Proofs.K3.M1.PBig.BigFree.DisjointFree
public import Core.Trusted.Proofs.K3.M1.PBig.Big5.Guarantees

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  The free-start A guarantees of `p_big`: the canonical `k3m1_pBigFam_aGuarantees`
  carried from every admissible start (free entry registers, the canonical
  empty reference state since `durableOfText p_big = none`) under the same
  hypotheses — the facts bundle `PBigFacts` over `p_big` and the run hypothesis
  `PBigRunOk` at the start state. Inside `p_big` no register is read before it
  is written (register `5` is written by the entry constant before the branch,
  register `0` by the size constant at `pBigBase + 4` before the allocation),
  so the free classification of `ClassFree.lean` applies with the canonical
  facts bundle. The discharged form `k3m1_pBig_aGuaranteesFree` mirrors
  `k3m1_pBig_aGuarantees`: declaration facts and startedness from the text,
  the classification from `cstep_pBig_class` and `PBigExtraOk`, and the
  residual run conditions `PBigRunOkResid`.
-/

/-- The free-start A guarantees of `p_big` over the facts bundle and the run
    hypothesis at the start state. -/
theorem k3m1_pBigFam_aGuaranteesFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_big h → h.faults = false → h.cpuFaults = false →
    ∀ (F : PBigFacts M h) (sInit : State) (ctl : Ctx → Ctl), AdmissibleStart sInit →
      sInit.dom = M.initDom p_big → sInit.durRegion = durableOfText p_big →
      AdmissibleCtl (M.code p_big) ctl →
    ∀ {es u}, ReachesBy (M.step p_big h) ⟨sInit, ctl, fun _ => 0, []⟩ es u →
    PBigRunOk sInit (emitted CEv.emit es) →
    M.AGuaranteesFrom p_big h sInit es := by
  intro h hrows hf hc F sInit ctl hs hdom hdurr hctl es u hr hrun
  have hclassFree : PBigStepClassFree (M := M) h :=
    pBigStepClassFree_of_canonical hE hc hf (pBig_pageWords_bound hrows) F.stepClass
  have hinv0 : PBigInvFree ⟨sInit, ctl, fun _ => 0, []⟩ :=
    pBigInvFree_init hE hs hdom hdurr hctl
  have hall : ∀ {P : State → Step → Prop},
      (∀ {s : State} {r : Step}, PBigFormX h s r → P s r) →
      AllSteps sInit (emitted CEv.emit es) P := by
    intro P hP
    have hres := (pBig_allSteps_reaches_free hclassFree hP hinv0 hr).2
    exact hres
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact hall pBig_memorySafeAt_formX
  · exact hall pBig_toctouFreeAt_formX
  · exact hall pBig_leakFreeAt_formX
  · exact hall pBig_noDownFlowAt_formX
  · exact ⟨hall pBig_cryptoHygienicAt_formX, hrun.2.1, hrun.2.2.1, hrun.2.2.2.1⟩
  · exact hall (P := erasureAt (M.decl p_big).outside) (fun hf => pBig_erasureAt_formX hf)
  · exact hall pBig_confinementAt_formX
  · exact hall pBig_lockDisciplineAt_formX
  · exact hall pBig_askProvenanceAt_formX
  · exact hall (pBig_ctEqDurAt_formX F.decl)
  · exact pBig_raceFree_of_reaches_free hclassFree hE hs hdom hdurr hctl hr hrun
  · intro d b hb
    rw [F.decl.budgetNone d] at hb
    cases hb
  · exact ⟨hall pBig_requiredAt_formX,
      pBig_requiredOrdered_of_reaches_free hclassFree hE hs hdom hdurr hctl hr hrun⟩
  · exact hall (pBig_crashConsistentAt_formX F.decl)
  · intro k _ img _
    exact F.decl.recoverAll img
  · exact hall (pBig_clausesHoldAt_formX (M := M))
  · exact hall (fun hf => pBig_boundsMetAt_any F.decl)
  · exact hall (pBig_faithfulAt_formX (M := M))
  · exact hall (pBig_outsideClearAt_formX F)
  · exact pBig_disjointRun_free hclassFree hE hs hdom hdurr hctl hr
  · exact hrun.2.2.2.2.2
  · exact hall (pBig_typedRun_formX (M := M))
  · exact hall (pBig_askOnceRun_formX (M := M))
  · exact hall (pBig_spawnOnceRun_formX (M := M))
  · exact hall (pBig_storesWithinLabelRun_formX (M := M))
  · exact hall (pBig_sharesConfinedRun_formX (M := M))
  · exact hall (pBig_readsFromRealRun_formX (M := M))
  · exact hall (pBig_releaseDeclaredAt_formX F.decl)
  · intro ch ts hch
    rw [F.decl.protocolNone ch] at hch
    cases hch
  · exact hall (pBig_reachAt_formX F.decl)
  · exact hall (pBig_crashScoped_formX F.decl)
  · exact hall (pBig_switchDeclaredAt_formX F.decl)

/-- The free-start A guarantees of `p_big`: the declaration facts and
    startedness premises are discharged from the text, the step classification
    from `cstep_pBig_class`, the residual extra facts and the residual run
    conditions at the start state. -/
theorem k3m1_pBig_aGuaranteesFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_big h → h.faults = false → h.cpuFaults = false →
    ∀ (hextra : PBigExtraOk (M := M) h) (sInit : State) (ctl : Ctx → Ctl),
    AdmissibleStart sInit → sInit.dom = M.initDom p_big →
    sInit.durRegion = durableOfText p_big → AdmissibleCtl (M.code p_big) ctl →
    ∀ {es u}, ReachesBy (M.step p_big h) ⟨sInit, ctl, fun _ => 0, []⟩ es u →
    PBigRunOkResid sInit (emitted CEv.emit es) →
    M.AGuaranteesFrom p_big h sInit es := by
  intro h hrows hf hc hextra sInit ctl hs hdom hdurr hctl es u hr hresid
  have hclass : PBigStepClass (M := M) h :=
    pBigStepClass_of_core_extra hE hc hf (pBig_pageWords_bound hrows) hextra
  have hclassFree : PBigStepClassFree (M := M) h :=
    pBigStepClassFree_of_canonical hE hc hf (pBig_pageWords_bound hrows) hclass
  have hinv0 : PBigInvFree ⟨sInit, ctl, fun _ => 0, []⟩ :=
    pBigInvFree_init hE hs hdom hdurr hctl
  have hctxne : ∀ {k : Nat} {st : Step}, (emitted CEv.emit es)[k]? = some st → st.ctx ≠ 1 := by
    intro k st hk
    have hall := (pBig_allSteps_reaches_free hclassFree (P := fun _ r => r.ctx ≠ 1)
      (fun hf => pBigForm_ctx_ne_one hf.1) hinv0 hr).2
    exact hall k st hk
  have hrun : PBigRunOk sInit (emitted CEv.emit es) := by
    refine ⟨?_, hresid.1, hresid.2.1, hresid.2.2.1, hresid.2.2.2.1, hresid.2.2.2.2⟩
    intro i j _ hctx1 _
    rcases hctx1 with ⟨r, hr1, hctx⟩ | ⟨r, hr1, hctx⟩
    · exact (hctxne hr1 hctx).elim
    · exact (hctxne hr1 hctx).elim
  exact k3m1_pBigFam_aGuaranteesFree hE h hrows hf hc
    ⟨pBigDeclFacts_of_text, hclass, pBig_grantStarted_vacuous, pBig_shareStarted_vacuous⟩
    sInit ctl hs hdom hdurr hctl hr hrun

end Gabbro.Core.Goal.M1
