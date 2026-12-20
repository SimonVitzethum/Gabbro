module

public import Core.Trusted.Proofs.K3.Goal.Ac.Pg.PrivLegsA
public import Core.Trusted.Proofs.K3.Goal.Ac.GenericA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- No budget is declared at `p_priv`. -/
theorem priv_decl_budget_none : ∀ d, (Decl.ofText p_priv).budget d = none := by
  intro d
  simp only [p_priv, decl_budget_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne]
  simp only [pPrivD]
  rfl

/-- No memory limit is declared at `p_priv`. -/
theorem priv_decl_memLimit_none : ∀ d, (Decl.ofText p_priv).memLimit d = none := by
  intro d
  simp only [p_priv, decl_memLimit_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne]
  simp only [pPrivD]
  rfl

/-- No hold limit is declared at `p_priv`. -/
theorem priv_decl_holdLimit_none : ∀ l, (Decl.ofText p_priv).holdLimit l = none := by
  intro l
  simp only [p_priv, decl_holdLimit_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne]
  simp only [pPrivD]
  rfl

/-- Recovery holds everywhere at `p_priv`. -/
theorem priv_decl_recover_true : ∀ w, (Decl.ofText p_priv).recover w = true := by
  intro w
  simp only [p_priv, decl_recover_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne]
  simp only [pPrivD]
  rfl

/-- No protocol is declared at `p_priv`. -/
theorem priv_decl_protocol_none : ∀ ch, (Decl.ofText p_priv).protocol ch = none := by
  intro ch
  simp only [p_priv, decl_protocol_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne]
  simp only [pPrivD]
  rfl

/-- No reach is declared at `p_priv`. -/
theorem priv_decl_reach_none : ∀ c, (Decl.ofText p_priv).reach c = none := by
  intro c
  simp only [p_priv, decl_reach_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne]
  simp only [pPrivD]
  rfl

/-- The per-step predicates of the generic legs at `p_priv`. -/
theorem priv_at1 {M : CodeModel} {h : Hw} :
    ∀ (s : State) (r : Step), AllowedPrivFree r →
      toctouFreeAt s r ∧ erasureAt (M.decl p_priv).outside s r ∧ confinementAt s r ∧
      lockDisciplineAt s r ∧ ctEqDurAt (M.decl p_priv).constDuration s r ∧
      clausesHoldAt s r ∧ faithfulAt s r ∧ outsideClearAt (M.decl p_priv) h s r ∧
      cryptoHygienicAt s r ∧ switchDeclaredAt (M.decl p_priv) s r := by
  intro s r hr
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact ⟨True.intro, True.intro, True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro, True.intro⟩

/-- No allowed step at `p_priv` flows down, releases undeclared or leaves the reach. -/
theorem priv_at2 {M : CodeModel} (hdev : ∀ c, deviceCtx p_priv c = false) :
    ∀ (s : State) (r : Step), AllowedPrivFree r →
      noDownFlowAt s r ∧ releaseDeclaredAt (M.decl p_priv) s r ∧
      reachAt { (M.decl p_priv) with outside :=
        fun c => (M.decl p_priv).outside c || deviceCtx p_priv c } s r := by
  intro s r hr
  have hreach : ∀ c, (M.decl p_priv).reach c = none := fun c => priv_decl_reach_none c
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩
  · refine ⟨True.intro, True.intro, ?_⟩
    intro rr hrreach
    change (M.decl p_priv).reach 0 = some rr at hrreach
    rw [hreach 0] at hrreach
    cases hrreach
  · refine ⟨?_, ?_, ?_⟩
    · show Flows 0 0
      rfl
    · intro hrel
      cases hrel
    · intro rr hrreach
      change (M.decl p_priv).reach 0 = some rr at hrreach
      rw [hreach 0] at hrreach
      cases hrreach
  · exact ⟨True.intro, True.intro, True.intro⟩
  · exact ⟨True.intro, True.intro, True.intro⟩
  · exact ⟨True.intro, True.intro, True.intro⟩
  · exact ⟨True.intro, True.intro, True.intro⟩
  · exact ⟨True.intro, True.intro, True.intro⟩
  · exact ⟨True.intro, True.intro, True.intro⟩
  · exact ⟨True.intro, True.intro, True.intro⟩
  · exact ⟨True.intro, True.intro, True.intro⟩
  · exact ⟨True.intro, True.intro, True.intro⟩
  · exact ⟨True.intro, True.intro, True.intro⟩

/-- The free-start A guarantees conjunct at `p_priv`. -/
theorem k3m1_priv_aGuaranteesFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_priv h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_priv →
      s.durRegion = durableOfText p_priv → AdmissibleCtl (M.code p_priv) ctl →
    ∀ {es u}, ReachesBy (M.step p_priv h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    M.AGuaranteesFrom p_priv h s es := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr
  have hstepEq : M.step p_priv h =
      CStep (elaborateText p_priv) (Decl.ofText p_priv) h := by
    simp only [CodeModel.step, CodeModel.decl, priv_code_eq hE]
  rw [hstepEq] at hr
  have hinit : InvPrivFree ⟨s, ctl, fun _ => 0, []⟩ :=
    invPrivFree_init hE hs hdom (hdurr.trans pPriv_text.2.2.2.2) hctl
  have hstable : h.stableHw = true := hrows.1 29 (by
    rw [pPriv_rowsOf hE]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))))))
  obtain ⟨-, -, hallowed⟩ := priv_class_reaches hf hc hstable hinit hr
  have hcells0 : ∀ l, s.cells l = none := fun l => congrFun hs.1 l
  have hdisj : DisjointRun s (emitted CEv.emit es) := by
    refine ⟨fun n _ b cell hcell => ?_, fun n _ b b' cell cell' hb _ => ?_⟩
    · have hnone := cells_none_after_gen (init := s) (run := (emitted CEv.emit es).take n) hcells0 (by
        intro s r hr hcell l
        rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l', rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;>
          first
            | exact hcell l
            | (show (s.cells l).map (fun cell => { cell with state := CellState.freed }) =
                none
               rw [hcell l]
               rfl)) (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hcell
      cases hcell
    · have hnone := cells_none_after_gen (init := s) (run := (emitted CEv.emit es).take n) hcells0 (by
        intro s r hr hcell l
        rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l', rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;>
          first
            | exact hcell l
            | (show (s.cells l).map (fun cell => { cell with state := CellState.freed }) =
                none
               rw [hcell l]
               rfl)) (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hb
      cases hb
  have hdev : ∀ c, deviceCtx p_priv c = false := by
    intro c
    show (devicesOfText p_priv).any (fun dv => dv.2.1 == c) = false
    have hd : devicesOfText p_priv = [] := by
      simp only [devicesOfText, pPriv_text.1, pPrivD]
      rfl
    rw [hd]
    rfl
  exact aGuaranteesFrom_of_allowed_gen
    (fun hr => privFree_ne_access hr) (fun hr => privFree_ne_wrap hr)
    (fun hr => privFree_ne_ctEq hr) (fun hr => privFree_ne_crypto hr)
    (fun hr => privFree_ne_erase hr) (fun hr => privFree_ne_lockAcquire hr)
    (fun hr => privFree_ne_lockWait hr) (fun hr => privFree_ne_lockRelease hr)
    (fun hr => privFree_ne_require hr) (fun hr => privFree_ne_switchDomain hr)
    (fun hr => privFree_ne_grant hr) (fun hr => privFree_ne_share hr)
    (fun hr => privFree_ne_spawn hr) (fun hr => privFree_ne_preempt hr)
    (fun hr => privFree_ne_join hr) (fun hr => privFree_ne_devWrite hr)
    (fun hr => privFree_ne_alloc hr) (fun hr => privFree_ne_sendAuth hr)
    (fun hr => privFree_capUsed_none hr) (fun hr => privFree_capEnded_none hr)
    (fun hr => privFree_not_writesMem hr)
    (fun s r hr => priv_at1 s r hr) (fun s r hr => priv_at2 hdev s r hr)
    (fun d => priv_decl_budget_none d) (fun d => priv_decl_memLimit_none d)
    (fun l => priv_decl_holdLimit_none l) (fun w => priv_decl_recover_true w)
    (fun ch => priv_decl_protocol_none ch)
    hallowed (priv_memorySafe_free hf hc hstable hinit hr) (priv_askOnce_free hf hc hstable hinit hr)
    (priv_askProv_free hf hc hstable hinit hr) (priv_leakFree_free hf hc hstable hinit hr) hdisj
    (allSteps_allowed_gen hallowed (by
      intro s r hr
      rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro))
    (allSteps_allowed_gen hallowed (by
      intro s r hr
      rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro))
    (allSteps_allowed_gen hallowed (by
      intro s r hr
      rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro))
    (allSteps_allowed_gen hallowed (by
      intro s r hr
      rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro))
    (allSteps_allowed_gen hallowed (by
      intro s r hr
      rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | rfl | ⟨d, rfl⟩ | ⟨c, d, rfl⟩ <;> exact True.intro))

/-- The canonical A guarantees conjunct at `p_priv`, from the free-start theorem. -/
theorem k3m1_priv_aGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_priv h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_priv h) (M.init p_priv) es u →
    M.AGuarantees p_priv h es :=
  fun h hrows hf hc {es u} hr =>
    aGuarantees_of_free (k3m1_priv_aGuaranteesFree hE h hrows hf hc) hr

end Gabbro.Core.Goal.M1.Ac
