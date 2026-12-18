module
public import Core.Trusted.Proofs.K3.M1.PBig.Big5.Race
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  The A guarantees of `p_big` over the facts bundle (assignment K3-BA2, as updated by
  the lead after the text repair): `k3m1_pBigFam_aGuarantees` over the hypothesis
  bundle `PBigFacts` (declaration facts, the escape-free step classification
  `PBigStepClass`, and the vacuous grant/share startedness) and the run hypothesis
  `PBigRunOk`. The declaration facts are instantiated from `pBig_declAt`/`pBig_decl`
  below; the classification hypothesis is the per-element form of the escape-free
  `pBig_a_class`/`cstep_pBig_class` of K3-BA1 (see `pBig_stepClass_of_class`).
-/

/-- The requirement predicate at a classified step of `p_big`. -/
theorem pBig_requiredAt_formX {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    requiredAt s r := by
  cases r with
  | require c p => exact hf.2.1
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 => exact True.intro
  | free x1 x2 x3 shp => exact True.intro
  | access x1 x2 x3 x4 x5 => exact True.intro
  | send x1 x2 x3 x4 x5 => exact True.intro
  | recv x1 x2 => exact True.intro
  | grant x1 x2 x3 x4 x5 => exact True.intro
  | quarantine x1 x2 => exact True.intro
  | endCtx x1 => exact True.intro
  | spawn x1 x2 x3 => exact True.intro
  | join x1 x2 => exact True.intro
  | switchDomain x1 x2 => exact True.intro
  | clockRead x1 x2 => exact True.intro
  | crypto x1 x2 x3 x4 x5 x6 => exact True.intro
  | wrap x1 x2 x3 => exact True.intro
  | lockAcquire x1 x2 x3 => exact True.intro
  | lockRelease x1 x2 => exact True.intro
  | ask x1 x2 => exact True.intro
  | ctEq x1 x2 x3 x4 => exact True.intro
  | protect x1 x2 => exact True.intro
  | fence x1 x2 => exact True.intro
  | revoke x1 x2 => exact True.intro
  | erase x1 x2 => exact True.intro
  | mark x1 x2 => exact True.intro
  | persist x1 x2 => exact True.intro
  | crash => exact True.intro
  | clause x1 x2 => exact True.intro
  | share x1 x2 x3 x4 => exact True.intro
  | fault x1 x2 => exact True.intro
  | lockWait x1 x2 => exact True.intro
  | tick x1 x2 x3 => exact True.intro
  | touch x1 x2 x3 => exact True.intro
  | spec x1 x2 x3 x4 x5 x6 x7 => exact True.intro
  | noise x1 x2 => exact True.intro
  | writeBack x1 => exact True.intro
  | glitch x1 x2 x3 x4 x5 => exact True.intro
  | preempt x1 x2 => exact True.intro
  | allocFail x1 x2 x3 x4 x5 x6 x7 x8 => exact True.intro
  | devWrite x1 x2 x3 => exact True.intro
  | drainDev x1 => exact True.intro
  | flushDev x1 x2 x3 => exact True.intro

/-- Crash consistency at a classified step of `p_big`: recovery holds everywhere. -/
theorem pBig_crashConsistentAt_formX {M : CodeModel} (F : PBigDeclFacts M) {h : Hw}
    {s : State} {r : Step} (_ : PBigFormX h s r) :
    crashConsistentAt (M.decl p_big) s r := by
  cases r with
  | crash =>
    intro img _
    exact F.recoverAll img
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 => exact True.intro
  | free x1 x2 x3 shp => exact True.intro
  | access x1 x2 x3 x4 x5 => exact True.intro
  | send x1 x2 x3 x4 x5 => exact True.intro
  | recv x1 x2 => exact True.intro
  | grant x1 x2 x3 x4 x5 => exact True.intro
  | quarantine x1 x2 => exact True.intro
  | endCtx x1 => exact True.intro
  | spawn x1 x2 x3 => exact True.intro
  | join x1 x2 => exact True.intro
  | switchDomain x1 x2 => exact True.intro
  | clockRead x1 x2 => exact True.intro
  | crypto x1 x2 x3 x4 x5 x6 => exact True.intro
  | wrap x1 x2 x3 => exact True.intro
  | lockAcquire x1 x2 x3 => exact True.intro
  | lockRelease x1 x2 => exact True.intro
  | ask x1 x2 => exact True.intro
  | ctEq x1 x2 x3 x4 => exact True.intro
  | protect x1 x2 => exact True.intro
  | fence x1 x2 => exact True.intro
  | revoke x1 x2 => exact True.intro
  | erase x1 x2 => exact True.intro
  | mark x1 x2 => exact True.intro
  | require x1 x2 => exact True.intro
  | persist x1 x2 => exact True.intro
  | clause x1 x2 => exact True.intro
  | share x1 x2 x3 x4 => exact True.intro
  | fault x1 x2 => exact True.intro
  | lockWait x1 x2 => exact True.intro
  | tick x1 x2 x3 => exact True.intro
  | touch x1 x2 x3 => exact True.intro
  | spec x1 x2 x3 x4 x5 x6 x7 => exact True.intro
  | noise x1 x2 => exact True.intro
  | writeBack x1 => exact True.intro
  | glitch x1 x2 x3 x4 x5 => exact True.intro
  | preempt x1 x2 => exact True.intro
  | allocFail x1 x2 x3 x4 x5 x6 x7 x8 => exact True.intro
  | devWrite x1 x2 x3 => exact True.intro
  | drainDev x1 => exact True.intro
  | flushDev x1 x2 x3 => exact True.intro

/-- Reach keeping at a classified step of `p_big`: no context declares a reach. -/
theorem pBig_reachAt_formX {M : CodeModel} (F : PBigDeclFacts M) {h : Hw} {s : State}
    {r : Step} (_ : PBigFormX h s r) :
    reachAt { (M.decl p_big) with outside := fun c => (M.decl p_big).outside c || deviceCtx p_big c } s r := by
  cases r with
  | send c m ch rl a =>
    intro rr hr
    have hr2 : (M.decl p_big).reach c = some rr := hr
    rw [F.reachNone c] at hr2
    cases hr2
  | ask c q =>
    intro rr hr
    have hr2 : (M.decl p_big).reach c = some rr := hr
    rw [F.reachNone c] at hr2
    cases hr2
  | grant c dst cap a shp =>
    intro rr hr
    have hr2 : (M.decl p_big).reach c = some rr := hr
    rw [F.reachNone c] at hr2
    cases hr2
  | share c dst cap shp =>
    intro rr hr
    have hr2 : (M.decl p_big).reach c = some rr := hr
    rw [F.reachNone c] at hr2
    cases hr2
  | spawn c c' d =>
    intro rr hr
    have hr2 : (M.decl p_big).reach c = some rr := hr
    rw [F.reachNone c] at hr2
    cases hr2
  | preempt c c' =>
    intro rr hr
    have hr2 : (M.decl p_big).reach c = some rr := hr
    rw [F.reachNone c] at hr2
    cases hr2
  | alloc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 => exact True.intro
  | free x1 x2 x3 shp => exact True.intro
  | access x1 x2 x3 x4 x5 => exact True.intro
  | recv x1 x2 => exact True.intro
  | quarantine x1 x2 => exact True.intro
  | endCtx x1 => exact True.intro
  | join x1 x2 => exact True.intro
  | switchDomain x1 x2 => exact True.intro
  | clockRead x1 x2 => exact True.intro
  | crypto x1 x2 x3 x4 x5 x6 => exact True.intro
  | wrap x1 x2 x3 => exact True.intro
  | lockAcquire x1 x2 x3 => exact True.intro
  | lockRelease x1 x2 => exact True.intro
  | ctEq x1 x2 x3 x4 => exact True.intro
  | protect x1 x2 => exact True.intro
  | fence x1 x2 => exact True.intro
  | revoke x1 x2 => exact True.intro
  | erase x1 x2 => exact True.intro
  | mark x1 x2 => exact True.intro
  | require x1 x2 => exact True.intro
  | persist x1 x2 => exact True.intro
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
  | devWrite x1 x2 x3 => exact True.intro
  | drainDev x1 => exact True.intro
  | flushDev x1 x2 x3 => exact True.intro

/-- The A guarantees of `p_big` over the facts bundle and the run hypothesis. -/
theorem k3m1_pBigFam_aGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_big h → h.faults = false → h.cpuFaults = false →
    ∀ (F : PBigFacts M h) {es u}, ReachesBy (M.step p_big h) (M.init p_big) es u →
    PBigRunOk (M.start p_big) (emitted CEv.emit es) →
    M.AGuarantees p_big h es := by
  intro h _ _ _ F es u hr hrun
  have hinv0 : PBigInv (M.init p_big) := pBigInv_init hE
  have hall : ∀ {P : State → Step → Prop},
      (∀ {s : State} {r : Step}, PBigFormX h s r → P s r) →
      AllSteps (M.start p_big) (emitted CEv.emit es) P := by
    intro P hP
    have hres := (pBig_allSteps_reaches F.stepClass hP hinv0 hr).2
    rwa [pBig_init_ref] at hres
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
  · exact pBig_raceFree_of_reaches F.stepClass hE hr hrun
  · intro d b hb
    rw [F.decl.budgetNone d] at hb
    cases hb
  · exact ⟨hall pBig_requiredAt_formX, pBig_requiredOrdered_of_reaches F.stepClass hE hr hrun⟩
  · exact hall (pBig_crashConsistentAt_formX F.decl)
  · intro k _ img _
    exact F.decl.recoverAll img
  · exact hall (pBig_clausesHoldAt_formX (M := M))
  · exact hall (fun hf => pBig_boundsMetAt_any F.decl)
  · exact hall (pBig_faithfulAt_formX (M := M))
  · exact hall (pBig_outsideClearAt_formX F)
  · exact pBig_disjointRun_of_reaches F.stepClass hE hr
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

/-- The declaration facts of `p_big` hold of its text. -/
theorem pBigDeclFacts_of_text {M : CodeModel} : PBigDeclFacts M := by
  obtain ⟨hout, -, hproto, hreach, hbudget, hmem, hhold, hrecover, hconst, -, -, -, -, -, -,
    hdevice, -, hdurable, hdevctx⟩ := pBig_declAt
  exact ⟨hout, hproto, hreach, hbudget, hmem, hhold, hrecover, hconst, pBig_decl.2.2,
    pBig_decl.1, pBig_decl.2.1, hdurable, hdevice, hdevctx⟩

/-- No grant step is classified at `p_big` after the text repair: the grant
    startedness premise is vacuous. -/
theorem pBig_grantStarted_vacuous {h : Hw} : ∀ {s : State} {c dst : Ctx} {cap : Cap}
    {a : Option Msg} {shp : Label}, PBigFormX h s (.grant c dst cap a shp) →
    (Decl.ofText p_big).outside c = false → (Decl.ofText p_big).outside dst = false →
    s.started dst = true ∧ s.ended dst = false := by
  intro s c dst cap a shp hf _ _
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ |
    ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq | ⟨l, heq⟩ | ⟨cap', ev, aa, dd', cell', heq, -⟩ |
    ⟨base, size, label, kind, purpose, dd', layout, exec, shp, heq, -⟩ |
    ⟨size, label, kind, purpose, dd', layout, exec, heq, -⟩ | ⟨cap', dd', shp, heq, hUs, hwrite⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨key, nloc, purpose, alg, dd', cell', ncell, ncap, heq, -⟩ | ⟨key, purpose, dd', cell', heq, -⟩ |
    ⟨key, dest', dcell, dcap, heq, -⟩ | ⟨aa, bb, dd', heq, -⟩ | ⟨o, heq, -⟩ | heq | heq | heq | heq | heq |
    heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | ⟨m, heq, -⟩ | heq <;>
    cases heq

/-- No share step is classified at `p_big` after the text repair: the share
    startedness premise is vacuous. -/
theorem pBig_shareStarted_vacuous {h : Hw} : ∀ {s : State} {c dst : Ctx} {cap : Cap} {shp : Label},
    PBigFormX h s (.share c dst cap shp) →
    (Decl.ofText p_big).outside c = false → (Decl.ofText p_big).outside dst = false →
    s.started dst = true ∧ s.ended dst = false := by
  intro s c dst cap shp hf _ _
  rcases hf.1 with ⟨c', dd', rd', heq, -⟩ | ⟨c', cell', w', heq, -⟩ | ⟨c', pc, n, cell', w', sc, ds, heq, -⟩ |
    ⟨cell', w', heq⟩ | ⟨m, heq, -⟩ | heq | ⟨l, heq⟩ | ⟨cap', ev, aa, dd', cell', heq, -⟩ |
    ⟨base, size, label, kind, purpose, dd', layout, exec, shp, heq, -⟩ |
    ⟨size, label, kind, purpose, dd', layout, exec, heq, -⟩ | ⟨cap', dd', shp, heq, hUs, hwrite⟩ | ⟨cap', heq, -⟩ |
    ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ | ⟨cap', heq, -⟩ |
    ⟨key, nloc, purpose, alg, dd', cell', ncell, ncap, heq, -⟩ | ⟨key, purpose, dd', cell', heq, -⟩ |
    ⟨key, dest', dcell, dcap, heq, -⟩ | ⟨aa, bb, dd', heq, -⟩ | ⟨o, heq, -⟩ | heq | heq | heq | heq | heq |
    heq | ⟨heq, -⟩ | ⟨heq, -⟩ | heq | ⟨m, ch, heq, -⟩ | ⟨m, heq, -⟩ | ⟨m, heq, -⟩ | heq <;>
    cases heq

/-- The page-word bound of a hardware choice satisfying the selected rows of
    `p_big`: a power of two (platform) of at most `512` (row `304`). -/
theorem pBig_pageWords_bound {M : CodeModel} {h : Hw} (hrows : M.rowsHold p_big h) :
    (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512 := by
  obtain ⟨hrows1, hplat, -⟩ := hrows
  have h304 : 304 ∈ M.rowsOf p_big := by
    unfold CodeModel.rowsOf
    rw [pBig_text.2.1]
    exact List.mem_cons_self
  have hle : h.pageWords ≤ 512 := hrows1 304 h304
  obtain ⟨k, -, hk⟩ := hplat.2.1
  exact ⟨⟨k, hk⟩, hle⟩

/-- The A guarantees of `p_big`: the declaration facts and startedness premises
    are discharged from the text, the step classification is discharged from
    `cstep_pBig_class`, the residual extra facts and the residual run conditions
    (see `PBigExtraOk` and `PBigRunOkResid` in `Big5/Class.lean`). -/
theorem k3m1_pBig_aGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_big h → h.faults = false → h.cpuFaults = false →
    ∀ (hextra : PBigExtraOk (M := M) h) {es u},
    ReachesBy (M.step p_big h) (M.init p_big) es u →
    PBigRunOkResid (M.start p_big) (emitted CEv.emit es) →
    M.AGuarantees p_big h es := by
  intro h hrows hf hc hextra es u hr hresid
  have hclass : PBigStepClass (M := M) h :=
    pBigStepClass_of_core_extra hE hc hf (pBig_pageWords_bound hrows) hextra
  have hinv0 : PBigInv (M.init p_big) := pBigInv_init hE
  have hctxne : ∀ {k : Nat} {st : Step}, (emitted CEv.emit es)[k]? = some st → st.ctx ≠ 1 := by
    intro k st hk
    have hall := (pBig_allSteps_reaches hclass (P := fun _ r => r.ctx ≠ 1)
      (fun hf => pBigForm_ctx_ne_one hf.1) hinv0 hr).2
    rw [pBig_init_ref] at hall
    exact hall k st hk
  have hrun : PBigRunOk (M.start p_big) (emitted CEv.emit es) := by
    refine ⟨?_, hresid.1, hresid.2.1, hresid.2.2.1, hresid.2.2.2.1, hresid.2.2.2.2⟩
    intro i j _ hctx1 _
    rcases hctx1 with ⟨r, hr1, hctx⟩ | ⟨r, hr1, hctx⟩
    · exact (hctxne hr1 hctx).elim
    · exact (hctxne hr1 hctx).elim
  exact k3m1_pBigFam_aGuarantees hE h hrows hf hc
    ⟨pBigDeclFacts_of_text, hclass, pBig_grantStarted_vacuous, pBig_shareStarted_vacuous⟩ hr hrun


end Gabbro.Core.Goal.M1
