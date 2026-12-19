module

public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.RaceR
public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.ResidWrapClause

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  The A guarantees of `p_big` over reachable states, and their unconditional
  forms: the facts bundle is the declaration facts alone (the classification
  is the reachable one of `ResidStep.lean`, discharged from the residual
  extra proof over reachable states, and the grant and share startedness
  premises are vacuous because no grant or share step is classified), and
  the run hypothesis is assembled from the residual run conditions proved
  in `ResidWrapClause.lean` and `ResidMarkLock.lean`.
-/

/-- Outside clearance at a classified step of `p_big` over reachable states:
    no grant or share step is classified, so no startedness is owed. -/
theorem pBig_outsideClearAt_R {M : CodeModel} (F : PBigDeclFacts M)
    {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    outsideClearAt (M.decl p_big) h s r := by
  cases r with
  | grant c dst cap a shp =>
    rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
      ⟨c', pc', n', cell', w', sc', ds', heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq |
      ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
      ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
      ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
      ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
      ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest', dcell', dcap', heq, -⟩ |
      ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq |
      ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m'', ch', heq, -⟩ | ⟨m''', heq, -⟩ |
      ⟨mS3, heq, -⟩ | heq <;>
      cases heq
  | share c dst cap shp =>
    rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ |
      ⟨c', pc', n', cell', w', sc', ds', heq, -⟩ | ⟨cell', w', heq⟩ | ⟨m', heq, -⟩ | heq |
      ⟨l', heq⟩ | ⟨cap', ev', aa', dd'', cell'', heq, -⟩ |
      ⟨base', size', label', kind', purpose', dd'', layout', exec', shp', heq, -⟩ |
      ⟨size'', label', kind', purpose', dd'', layout', exec', heq, -⟩ |
      ⟨cap', dd'', shp', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
      ⟨key', nloc', purpose', alg', dd'', cell'', ncell', ncap', heq, -⟩ |
      ⟨key', purpose', dd'', cell'', heq, -⟩ | ⟨key', dest', dcell', dcap', heq, -⟩ |
      ⟨aa'', bb', dd'', heq, -⟩ | ⟨o', heq, -⟩ | heq | heq | heq | heq | heq | heq |
      ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m'', ch', heq, -⟩ | ⟨m''', heq, -⟩ |
      ⟨mS3, heq, -⟩ | heq <;>
      cases heq
  | spawn c c' d =>
    exact F.outsideFalse c'
  | preempt c c' =>
    exact F.deviceFalse c'
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 => exact True.intro
  | free x1 x2 x3 shp => exact True.intro
  | access x1 x2 x3 x4 x5 => exact True.intro
  | quarantine x1 x2 => exact True.intro
  | crypto x1 x2 x3 x4 x5 x6 => exact True.intro
  | wrap x1 x2 x3 => exact True.intro
  | ctEq x1 x2 x3 x4 => exact True.intro
  | protect x1 x2 => exact True.intro
  | revoke x1 x2 => exact True.intro
  | erase x1 x2 => exact True.intro
  | persist x1 x2 => exact True.intro
  | send x1 x2 x3 x4 x5 => exact True.intro
  | recv x1 x2 => exact True.intro
  | endCtx x1 => exact True.intro
  | join x1 x2 => exact True.intro
  | switchDomain x1 x2 => exact True.intro
  | clockRead x1 x2 => exact True.intro
  | lockAcquire x1 x2 x3 => exact True.intro
  | lockRelease x1 x2 => exact True.intro
  | ask x1 x2 => exact True.intro
  | fence x1 x2 => exact True.intro
  | mark x1 x2 => exact True.intro
  | require x1 x2 => exact True.intro
  | crash => exact True.intro
  | clause x1 x2 => exact True.intro
  | fault x1 x2 => exact True.intro
  | lockWait x1 x2 => exact True.intro
  | tick x1 x2 x3 => exact True.intro
  | touch x1 x2 x3 => exact True.intro
  | spec x1 x2 x3 x4 x5 x6 x7 => exact True.intro
  | noise x1 x2 => exact True.intro
  | writeBack x1 => exact True.intro
  | glitch x1 x2 x3 x4 x5 => exact True.intro
  | allocFail x1 x2 x3 x4 x5 x6 x7 x8 => exact True.intro
  | devWrite c via ev =>
    have h1 := hf.1
    simp only [PBigForm, reduceCtorEq, false_or, exists_false, false_and, or_false] at h1
  | drainDev x1 => exact True.intro
  | flushDev x1 x2 x3 => exact True.intro

/-- The A guarantees of `p_big` over a reachable start state, from the
    declaration facts and the run hypothesis at that state. -/
theorem k3m1_pBigFam_aGuaranteesR {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_big h → h.faults = false → h.cpuFaults = false →
    ∀ (F : PBigDeclFacts M) {u0 : CSys}, PBigInvR u0 →
    ∀ {es u}, ReachesBy (M.step p_big h) u0 es u →
    PBigRunOk u0.ref (emitted CEv.emit es) →
    M.AGuaranteesFrom p_big h u0.ref es := by
  intro h hrows hf hc F u0 hu0 es u hr hrun
  have hclassR : PBigStepClassR (M := M) h :=
    pBigStepClassR_of_extra hE hc hf (pBig_pageWords_bound hrows)
  have hall : ∀ {P : State → Step → Prop},
      (∀ {s : State} {r : Step}, PBigFormX h s r → P s r) →
      AllSteps u0.ref (emitted CEv.emit es) P := by
    intro P hP
    have hres := (pBig_allSteps_reachesR hclassR hP hu0 hr).2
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
  · exact hall (pBig_ctEqDurAt_formX F)
  · exact pBig_raceFree_of_reachesR hclassR hE hu0 hr hrun
  · intro d b hb
    rw [F.budgetNone d] at hb
    cases hb
  · exact ⟨hall pBig_requiredAt_formX,
      pBig_requiredOrdered_of_reachesR hclassR hE hu0 hr hrun⟩
  · exact hall (pBig_crashConsistentAt_formX F)
  · intro k _ img _
    exact F.recoverAll img
  · exact hall (pBig_clausesHoldAt_formX (M := M))
  · exact hall (fun hf => pBig_boundsMetAt_any F)
  · exact hall (pBig_faithfulAt_formX (M := M))
  · exact hall (pBig_outsideClearAt_R F)
  · exact pBig_disjointRunR hclassR hE hu0 hr
  · exact hrun.2.2.2.2.2
  · exact hall (pBig_typedRun_formX (M := M))
  · exact hall (pBig_askOnceRun_formX (M := M))
  · exact hall (pBig_spawnOnceRun_formX (M := M))
  · exact hall (pBig_storesWithinLabelRun_formX (M := M))
  · exact hall (pBig_sharesConfinedRun_formX (M := M))
  · exact hall (pBig_readsFromRealRun_formX (M := M))
  · exact hall (pBig_releaseDeclaredAt_formX F)
  · intro ch ts hch
    rw [F.protocolNone ch] at hch
    cases hch
  · exact hall (pBig_reachAt_formX F)
  · exact hall (pBig_crashScoped_formX F)
  · exact hall (pBig_switchDeclaredAt_formX F)

/-- The residual run conditions of `p_big` over a reachable run. -/
theorem pBigRunOkResid_of_invR {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512)
    {u0 : CSys} (hu0 : PBigInvR u0) (hmark0 : u0.ref.marked = [])
    {es : List (Option CEv)} {u : CSys} (hr : ReachesBy (M.step p_big h) u0 es u) :
    PBigRunOkResid u0.ref (emitted CEv.emit es) :=
  ⟨fun i j c0 key0 dest0 c1 via0 ev auth0 dur0 hiwrap hjacc hij hloc hkind =>
      pBig_wrap_access_resid hM hc hf hpw hu0 hr i j c0 key0 dest0 c1 via0 ev auth0 dur0 hij
        hiwrap hjacc hloc hkind,
    fun i j c0 key0 dest0 c2 a0 b0 d1 hiwrap hjct hij hdisj =>
      pBig_wrap_ctEq_resid hM hc hf hpw hu0 hr i j c0 key0 dest0 c2 a0 b0 d1 hij hiwrap hjct
        hdisj,
    fun i j c0 key0 dest0 c2 via0 hiwrap hjpers hij hloc =>
      pBig_wrap_persist_resid hM hc hf hpw hu0 hr i j c0 key0 dest0 c2 via0 hij hiwrap
        hjpers hloc,
    pBig_mark_before_require hM hc hf hpw hu0 hmark0 hr,
    pBig_lock_release_or_crash hM hc hf hpw hu0 hr⟩

/-- The ctx-`1` race clause of `PBigRunOk` from the classification. -/
theorem pBigRunOk_of_residR {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512)
    {u0 : CSys} (hu0 : PBigInvR u0)
    {es : List (Option CEv)} {u : CSys} (hr : ReachesBy (M.step p_big h) u0 es u)
    (hresid : PBigRunOkResid u0.ref (emitted CEv.emit es)) :
    PBigRunOk u0.ref (emitted CEv.emit es) := by
  have hclassR : PBigStepClassR (M := M) h := pBigStepClassR_of_extra hM hc hf hpw
  have hctxne : ∀ {k : Nat} {st : Step}, (emitted CEv.emit es)[k]? = some st → st.ctx ≠ 1 := by
    intro k st hk
    have hall := (pBig_allSteps_reachesR hclassR (P := fun _ r => r.ctx ≠ 1)
      (fun hf => pBigForm_ctx_ne_one hf.1) hu0 hr).2
    exact hall k st hk
  refine ⟨?_, hresid.1, hresid.2.1, hresid.2.2.1, hresid.2.2.2.1, hresid.2.2.2.2⟩
  intro i j _ hctx1 _
  rcases hctx1 with ⟨r, hr1, hctx⟩ | ⟨r, hr1, hctx⟩
  · exact (hctxne hr1 hctx).elim
  · exact (hctxne hr1 hctx).elim

/-- The A guarantees of `p_big`, unconditionally. -/
theorem k3m1_pBig_aGuarantees_uncond {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_big h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_big h) (M.init p_big) es u →
    M.AGuarantees p_big h es := by
  intro h hrows hf hc es u hr
  have hu0 : PBigInvR (M.init p_big) := pBigInvR_init hE
  have hresid : PBigRunOkResid (M.start p_big) (emitted CEv.emit es) :=
    pBigRunOkResid_of_invR hE hc hf (pBig_pageWords_bound hrows) hu0 rfl hr
  have hrun : PBigRunOk (M.start p_big) (emitted CEv.emit es) :=
    pBigRunOk_of_residR hE hc hf (pBig_pageWords_bound hrows) hu0 hr hresid
  exact k3m1_pBigFam_aGuaranteesR hE h hrows hf hc pBigDeclFacts_of_text hu0 hr hrun

/-- The free-start A guarantees of `p_big`, unconditionally. -/
theorem k3m1_pBig_aGuaranteesFree_uncond {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_big h → h.faults = false → h.cpuFaults = false →
    ∀ (sInit : State) (ctl : Ctx → Ctl), AdmissibleStart sInit →
      sInit.dom = M.initDom p_big → sInit.durRegion = durableOfText p_big →
      AdmissibleCtl (M.code p_big) ctl →
    ∀ {es u}, ReachesBy (M.step p_big h) ⟨sInit, ctl, fun _ => 0, []⟩ es u →
    M.AGuaranteesFrom p_big h sInit es := by
  intro h hrows hf hc sInit ctl hs hdom hdurr hctl es u hr
  have hu0 : PBigInvR ⟨sInit, ctl, fun _ => 0, []⟩ :=
    pBigInvR_init_free hE hs hdom hdurr hctl
  have hmark0 : (⟨sInit, ctl, fun _ => 0, []⟩ : CSys).ref.marked = [] := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hmarked, -⟩ := hs
    exact hmarked
  have hresid : PBigRunOkResid sInit (emitted CEv.emit es) :=
    pBigRunOkResid_of_invR hE hc hf (pBig_pageWords_bound hrows) hu0 hmark0 hr
  have hrun : PBigRunOk sInit (emitted CEv.emit es) :=
    pBigRunOk_of_residR hE hc hf (pBig_pageWords_bound hrows) hu0 hr hresid
  exact k3m1_pBigFam_aGuaranteesR hE h hrows hf hc pBigDeclFacts_of_text hu0 hr hrun

end Gabbro.Core.Goal.M1
