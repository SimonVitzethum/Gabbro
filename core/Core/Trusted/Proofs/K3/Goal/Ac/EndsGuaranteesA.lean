module

public import Core.Trusted.Proofs.K3.Goal.Ac.EndsLegsA
public import Core.Trusted.Proofs.K3.Goal.Ac.GenericA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- No budget is declared at `p_ends`. -/
theorem ends_decl_budget_none : ∀ d, (Decl.ofText p_ends).budget d = none := by
  intro d
  simp only [p_ends, decl_budget_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
  simp only [pEndsD]
  rfl

/-- No memory limit is declared at `p_ends`. -/
theorem ends_decl_memLimit_none : ∀ d, (Decl.ofText p_ends).memLimit d = none := by
  intro d
  simp only [p_ends, decl_memLimit_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
  simp only [pEndsD]
  rfl

/-- No hold limit is declared at `p_ends`. -/
theorem ends_decl_holdLimit_none : ∀ l, (Decl.ofText p_ends).holdLimit l = none := by
  intro l
  simp only [p_ends, decl_holdLimit_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
  simp only [pEndsD]
  rfl

/-- Recovery holds everywhere at `p_ends`. -/
theorem ends_decl_recover_true : ∀ w, (Decl.ofText p_ends).recover w = true := by
  intro w
  simp only [p_ends, decl_recover_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
  simp only [pEndsD]
  rfl

/-- No protocol is declared at `p_ends`. -/
theorem ends_decl_protocol_none : ∀ ch, (Decl.ofText p_ends).protocol ch = none := by
  intro ch
  simp only [p_ends, decl_protocol_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
  simp only [pEndsD]
  rfl

/-- No reach is declared at `p_ends`. -/
theorem ends_decl_reach_none : ∀ c, (Decl.ofText p_ends).reach c = none := by
  intro c
  simp only [p_ends, decl_reach_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
  simp only [pEndsD]
  rfl

/-- The per-step predicates of the generic legs at `p_ends`. -/
theorem ends_at1 {M : CodeModel} {h : Hw} :
    ∀ (s : State) (r : Step), AllowedEndsFree r →
      toctouFreeAt s r ∧ erasureAt (M.decl p_ends).outside s r ∧ confinementAt s r ∧
      lockDisciplineAt s r ∧ ctEqDurAt (M.decl p_ends).constDuration s r ∧
      clausesHoldAt s r ∧ faithfulAt s r ∧ outsideClearAt (M.decl p_ends) h s r ∧
      cryptoHygienicAt s r ∧ switchDeclaredAt (M.decl p_ends) s r := by
  intro s r hr
  rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩ <;> exact ⟨True.intro, True.intro, True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro, True.intro⟩

/-- No allowed step at `p_ends` flows down, releases undeclared or leaves the reach. -/
theorem ends_at2 {M : CodeModel} (hdev : ∀ c, deviceCtx p_ends c = false) :
    ∀ (s : State) (r : Step), AllowedEndsFree r →
      noDownFlowAt s r ∧ releaseDeclaredAt (M.decl p_ends) s r ∧
      reachAt { (M.decl p_ends) with outside :=
        fun c => (M.decl p_ends).outside c || deviceCtx p_ends c } s r := by
  intro s r hr
  have hreach : ∀ c, (M.decl p_ends).reach c = none := fun c => ends_decl_reach_none c
  rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩
  · refine ⟨True.intro, True.intro, ?_⟩
    intro rr hrreach
    change (M.decl p_ends).reach 0 = some rr at hrreach
    rw [hreach 0] at hrreach
    cases hrreach
  · refine ⟨?_, ?_, ?_⟩
    · show Flows 0 0
      rfl
    · intro hrel
      cases hrel
    · intro rr hrreach
      change (M.decl p_ends).reach 0 = some rr at hrreach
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

/-- The free-start A guarantees conjunct at `p_ends`. -/
theorem k3m1_ends_aGuaranteesFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_ends h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_ends →
      s.durRegion = durableOfText p_ends → AdmissibleCtl (M.code p_ends) ctl →
    ∀ {es u}, ReachesBy (M.step p_ends h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    M.AGuaranteesFrom p_ends h s es := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr
  have hstable : h.stableHw = true := hrows.1 29 (by
    rw [pEnds_rowsOf hE]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hstepEq : M.step p_ends h =
      CStep (elaborateText p_ends) (Decl.ofText p_ends) h := by
    simp only [CodeModel.step, CodeModel.decl, ends_code_eq hE]
  rw [hstepEq] at hr
  have hinit : InvEndsFree ⟨s, ctl, fun _ => 0, []⟩ :=
    invEndsFree_init hE hs hdom (hdurr.trans pEnds_text.2.2.2.2) hctl
  obtain ⟨-, -, hallowed⟩ := ends_class_reaches hf hc hstable hinit hr
  have hcells0 : ∀ l, s.cells l = none := fun l => congrFun hs.1 l
  have hdisj : DisjointRun s (emitted CEv.emit es) := by
    refine ⟨fun n _ b cell hcell => ?_, fun n _ b b' cell cell' hb _ => ?_⟩
    · have hnone := cells_none_after_gen (init := s) (run := (emitted CEv.emit es).take n) hcells0 (by
        intro s r hr hcell l
        rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l', rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | rfl | ⟨c, d, rfl⟩ <;>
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
        rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l', rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | rfl | ⟨c, d, rfl⟩ <;>
          first
            | exact hcell l
            | (show (s.cells l).map (fun cell => { cell with state := CellState.freed }) =
                none
               rw [hcell l]
               rfl)) (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hb
      cases hb
  have hdev : ∀ c, deviceCtx p_ends c = false := by
    intro c
    show (devicesOfText p_ends).any (fun dv => dv.2.1 == c) = false
    have hd : devicesOfText p_ends = [] := by
      simp only [devicesOfText, pEnds_text.1, pEndsD]
      rfl
    rw [hd]
    rfl
  exact aGuaranteesFrom_of_allowed_gen
    (fun hr => endsFree_ne_access hr) (fun hr => endsFree_ne_wrap hr)
    (fun hr => endsFree_ne_ctEq hr) (fun hr => endsFree_ne_crypto hr)
    (fun hr => endsFree_ne_erase hr) (fun hr => endsFree_ne_lockAcquire hr)
    (fun hr => endsFree_ne_lockWait hr) (fun hr => endsFree_ne_lockRelease hr)
    (fun hr => endsFree_ne_require hr) (fun hr => endsFree_ne_switchDomain hr)
    (fun hr => endsFree_ne_grant hr) (fun hr => endsFree_ne_share hr)
    (fun hr => endsFree_ne_spawn hr) (fun hr => endsFree_ne_preempt hr)
    (fun hr => endsFree_ne_join hr) (fun hr => endsFree_ne_devWrite hr)
    (fun hr => endsFree_ne_alloc hr) (fun hr => endsFree_ne_sendAuth hr)
    (fun hr => endsFree_capUsed_none hr) (fun hr => endsFree_capEnded_none hr)
    (fun hr => endsFree_not_writesMem hr)
    (fun s r hr => ends_at1 s r hr) (fun s r hr => ends_at2 hdev s r hr)
    (fun d => ends_decl_budget_none d) (fun d => ends_decl_memLimit_none d)
    (fun l => ends_decl_holdLimit_none l) (fun w => ends_decl_recover_true w)
    (fun ch => ends_decl_protocol_none ch)
    hallowed (ends_memorySafe_free hf hc hstable hinit hr) (ends_askOnce_free hf hc hstable hinit hr)
    (ends_askProv_free hf hc hstable hinit hr) (ends_leakFree_free hf hc hstable hinit hr) hdisj
    (allSteps_allowed_gen hallowed (by
      intro s r hr
      rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | rfl | ⟨c, d, rfl⟩ <;> exact True.intro))
    (allSteps_allowed_gen hallowed (by
      intro s r hr
      rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | rfl | ⟨c, d, rfl⟩ <;> exact True.intro))
    (allSteps_allowed_gen hallowed (by
      intro s r hr
      rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | rfl | ⟨c, d, rfl⟩ <;> exact True.intro))
    (allSteps_allowed_gen hallowed (by
      intro s r hr
      rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | rfl | ⟨c, d, rfl⟩ <;> exact True.intro))
    (allSteps_allowed_gen hallowed (by
      intro s r hr
      rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | rfl | ⟨c, d, rfl⟩ <;> exact True.intro))

/-- The canonical A guarantees conjunct at `p_ends`, from the free-start theorem. -/
theorem k3m1_ends_aGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_ends h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_ends h) (M.init p_ends) es u →
    M.AGuarantees p_ends h es :=
  fun h hrows hf hc {es u} hr =>
    aGuarantees_of_free (k3m1_ends_aGuaranteesFree hE h hrows hf hc) hr

end Gabbro.Core.Goal.M1.Ac
