module

public import Core.Trusted.Proofs.K3.Goal.Ac.TermLegsA
public import Core.Trusted.Proofs.K3.Goal.Ac.GenericA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- No budget is declared at `p_term`. -/
theorem term_decl_budget_none : ∀ d, (Decl.ofText p_term).budget d = none := by
  intro d
  simp only [p_term, decl_budget_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne]
  simp only [pTermD]
  rfl

/-- No memory limit is declared at `p_term`. -/
theorem term_decl_memLimit_none : ∀ d, (Decl.ofText p_term).memLimit d = none := by
  intro d
  simp only [p_term, decl_memLimit_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne]
  simp only [pTermD]
  rfl

/-- No hold limit is declared at `p_term`. -/
theorem term_decl_holdLimit_none : ∀ l, (Decl.ofText p_term).holdLimit l = none := by
  intro l
  simp only [p_term, decl_holdLimit_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne]
  simp only [pTermD]
  rfl

/-- Recovery holds everywhere at `p_term`. -/
theorem term_decl_recover_true : ∀ w, (Decl.ofText p_term).recover w = true := by
  intro w
  simp only [p_term, decl_recover_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne]
  simp only [pTermD]
  rfl

/-- No protocol is declared at `p_term`. -/
theorem term_decl_protocol_none : ∀ ch, (Decl.ofText p_term).protocol ch = none := by
  intro ch
  simp only [p_term, decl_protocol_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne]
  simp only [pTermD]
  rfl

/-- No reach is declared at `p_term`. -/
theorem term_decl_reach_none : ∀ c, (Decl.ofText p_term).reach c = none := by
  intro c
  simp only [p_term, decl_reach_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne]
  simp only [pTermD]
  rfl

/-- The per-step predicates of the generic legs at `p_term`. -/
theorem term_at1 {M : CodeModel} {h : Hw} :
    ∀ (s : State) (r : Step), AllowedTermFree r →
      toctouFreeAt s r ∧ erasureAt (M.decl p_term).outside s r ∧ confinementAt s r ∧
      lockDisciplineAt s r ∧ ctEqDurAt (M.decl p_term).constDuration s r ∧
      clausesHoldAt s r ∧ faithfulAt s r ∧ outsideClearAt (M.decl p_term) h s r ∧
      cryptoHygienicAt s r ∧ switchDeclaredAt (M.decl p_term) s r := by
  intro s r hr
  rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl <;> exact ⟨True.intro, True.intro, True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro, True.intro⟩

/-- No allowed step at `p_term` flows down, releases undeclared or leaves the reach. -/
theorem term_at2 {M : CodeModel} (hdev : ∀ c, deviceCtx p_term c = false) :
    ∀ (s : State) (r : Step), AllowedTermFree r →
      noDownFlowAt s r ∧ releaseDeclaredAt (M.decl p_term) s r ∧
      reachAt { (M.decl p_term) with outside :=
        fun c => (M.decl p_term).outside c || deviceCtx p_term c } s r := by
  intro s r hr
  have hreach : ∀ c, (M.decl p_term).reach c = none := fun c => term_decl_reach_none c
  rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl
  · refine ⟨True.intro, True.intro, ?_⟩
    intro rr hrreach
    change (M.decl p_term).reach 0 = some rr at hrreach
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

/-- The free-start A guarantees conjunct at `p_term`. -/
theorem k3m1_term_aGuaranteesFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_term h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_term →
      s.durRegion = durableOfText p_term → AdmissibleCtl (M.code p_term) ctl →
    ∀ {es u}, ReachesBy (M.step p_term h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    M.AGuaranteesFrom p_term h s es := by
  intro h _ hf hc s ctl hs hdom hdurr hctl es u hr
  have hstepEq : M.step p_term h =
      CStep (elaborateText p_term) (Decl.ofText p_term) h := by
    simp only [CodeModel.step, CodeModel.decl, term_code_eq hE]
  rw [hstepEq] at hr
  have hinit : InvTermFree ⟨s, ctl, fun _ => 0, []⟩ :=
    invTermFree_init hE hs hdom (hdurr.trans pTerm_text.2.2.2.2) hctl
  obtain ⟨-, -, hallowed⟩ := term_class_reaches hf hc hinit hr
  have hcells0 : ∀ l, s.cells l = none := fun l => congrFun hs.1 l
  have hdisj : DisjointRun s (emitted CEv.emit es) := by
    refine ⟨fun n _ b cell hcell => ?_, fun n _ b b' cell cell' hb _ => ?_⟩
    · have hnone := cells_none_after_gen (init := s) (run := (emitted CEv.emit es).take n) hcells0 (by
        intro s r hr hcell l
        rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l', rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | rfl <;>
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
        rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l', rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | rfl <;>
          first
            | exact hcell l
            | (show (s.cells l).map (fun cell => { cell with state := CellState.freed }) =
                none
               rw [hcell l]
               rfl)) (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hb
      cases hb
  have hdev : ∀ c, deviceCtx p_term c = false := by
    intro c
    show (devicesOfText p_term).any (fun dv => dv.2.1 == c) = false
    have hd : devicesOfText p_term = [] := by
      simp only [devicesOfText, pTerm_text.1, pTermD]
      rfl
    rw [hd]
    rfl
  exact aGuaranteesFrom_of_allowed_gen
    (fun hr => termFree_ne_access hr) (fun hr => termFree_ne_wrap hr)
    (fun hr => termFree_ne_ctEq hr) (fun hr => termFree_ne_crypto hr)
    (fun hr => termFree_ne_erase hr) (fun hr => termFree_ne_lockAcquire hr)
    (fun hr => termFree_ne_lockWait hr) (fun hr => termFree_ne_lockRelease hr)
    (fun hr => termFree_ne_require hr) (fun hr => termFree_ne_switchDomain hr)
    (fun hr => termFree_ne_grant hr) (fun hr => termFree_ne_share hr)
    (fun hr => termFree_ne_spawn hr) (fun hr => termFree_ne_preempt hr)
    (fun hr => termFree_ne_join hr) (fun hr => termFree_ne_devWrite hr)
    (fun hr => termFree_ne_alloc hr) (fun hr => termFree_ne_sendAuth hr)
    (fun hr => termFree_capUsed_none hr) (fun hr => termFree_capEnded_none hr)
    (fun hr => termFree_not_writesMem hr)
    (fun s r hr => term_at1 s r hr) (fun s r hr => term_at2 hdev s r hr)
    (fun d => term_decl_budget_none d) (fun d => term_decl_memLimit_none d)
    (fun l => term_decl_holdLimit_none l) (fun w => term_decl_recover_true w)
    (fun ch => term_decl_protocol_none ch)
    hallowed (term_memorySafe_free hf hc hinit hr) (term_askOnce_free hf hc hinit hr)
    (term_askProv_free hf hc hinit hr) (term_leakFree_free hf hc hinit hr) hdisj
    (allSteps_allowed_gen hallowed (by
      intro s r hr
      rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | rfl <;> exact True.intro))
    (allSteps_allowed_gen hallowed (by
      intro s r hr
      rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | rfl <;> exact True.intro))
    (allSteps_allowed_gen hallowed (by
      intro s r hr
      rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | rfl <;> exact True.intro))
    (allSteps_allowed_gen hallowed (by
      intro s r hr
      rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | rfl <;> exact True.intro))
    (allSteps_allowed_gen hallowed (by
      intro s r hr
      rcases hr with ⟨q, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | rfl <;> exact True.intro))

/-- The canonical A guarantees conjunct at `p_term`, from the free-start theorem. -/
theorem k3m1_term_aGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_term h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_term h) (M.init p_term) es u →
    M.AGuarantees p_term h es :=
  fun h hrows hf hc {es u} hr =>
    aGuarantees_of_free (k3m1_term_aGuaranteesFree hE h hrows hf hc) hr

end Gabbro.Core.Goal.M1.Ac
