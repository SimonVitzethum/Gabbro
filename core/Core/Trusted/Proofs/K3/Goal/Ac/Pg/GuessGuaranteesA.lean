module

public import Core.Trusted.Proofs.K3.Goal.Ac.Pg.GuessLegsA
public import Core.Trusted.Proofs.K3.Goal.Ac.GenericA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- No budget is declared at `p_guess`. -/
theorem guess_decl_budget_none : ∀ d, (Decl.ofText p_guess).budget d = none := by
  intro d
  simp only [p_guess, decl_budget_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
  simp only [pGuessD]
  rfl

/-- No memory limit is declared at `p_guess`. -/
theorem guess_decl_memLimit_none : ∀ d, (Decl.ofText p_guess).memLimit d = none := by
  intro d
  simp only [p_guess, decl_memLimit_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
  simp only [pGuessD]
  rfl

/-- No hold limit is declared at `p_guess`. -/
theorem guess_decl_holdLimit_none : ∀ l, (Decl.ofText p_guess).holdLimit l = none := by
  intro l
  simp only [p_guess, decl_holdLimit_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
  simp only [pGuessD]
  rfl

/-- Recovery holds everywhere at `p_guess`. -/
theorem guess_decl_recover_true : ∀ w, (Decl.ofText p_guess).recover w = true := by
  intro w
  simp only [p_guess, decl_recover_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
  simp only [pGuessD]
  rfl

/-- No protocol is declared at `p_guess`. -/
theorem guess_decl_protocol_none : ∀ ch, (Decl.ofText p_guess).protocol ch = none := by
  intro ch
  simp only [p_guess, decl_protocol_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
  simp only [pGuessD]
  rfl

/-- No reach is declared at `p_guess`. -/
theorem guess_decl_reach_none : ∀ c, (Decl.ofText p_guess).reach c = none := by
  intro c
  simp only [p_guess, decl_reach_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
  simp only [pGuessD]
  rfl

/-- The per-step predicates of the generic legs at `p_guess`. -/
theorem guess_at1 {M : CodeModel} {h : Hw} :
    ∀ (s : State) (r : Step), AllowedGuessFree r →
      toctouFreeAt s r ∧ erasureAt (M.decl p_guess).outside s r ∧ confinementAt s r ∧
      lockDisciplineAt s r ∧ ctEqDurAt (M.decl p_guess).constDuration s r ∧
      clausesHoldAt s r ∧ faithfulAt s r ∧ outsideClearAt (M.decl p_guess) h s r ∧
      cryptoHygienicAt s r ∧ switchDeclaredAt (M.decl p_guess) s r := by
  intro s r hr
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩ <;> exact ⟨True.intro, True.intro, True.intro, True.intro, True.intro,
      True.intro, True.intro, True.intro, True.intro, True.intro⟩

/-- No allowed step at `p_guess` flows down, releases undeclared or leaves the reach. -/
theorem guess_at2 {M : CodeModel} (hdev : ∀ c, deviceCtx p_guess c = false) :
    ∀ (s : State) (r : Step), AllowedGuessFree r →
      noDownFlowAt s r ∧ releaseDeclaredAt (M.decl p_guess) s r ∧
      reachAt { (M.decl p_guess) with outside :=
        fun c => (M.decl p_guess).outside c || deviceCtx p_guess c } s r := by
  intro s r hr
  have hreach : ∀ c, (M.decl p_guess).reach c = none := fun c => guess_decl_reach_none c
  rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    rfl | ⟨c, d, rfl⟩
  · refine ⟨True.intro, True.intro, ?_⟩
    intro rr hrreach
    change (M.decl p_guess).reach 0 = some rr at hrreach
    rw [hreach 0] at hrreach
    cases hrreach
  · refine ⟨?_, ?_, ?_⟩
    · show Flows 0 0
      rfl
    · intro hrel
      cases hrel
    · intro rr hrreach
      change (M.decl p_guess).reach 0 = some rr at hrreach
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

/-- The free-start A guarantees conjunct at `p_guess`. -/
theorem k3m1_guess_aGuaranteesFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_guess h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_guess →
      s.durRegion = durableOfText p_guess → AdmissibleCtl (M.code p_guess) ctl →
    ∀ {es u}, ReachesBy (M.step p_guess h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    M.AGuaranteesFrom p_guess h s es := by
  intro h hrows hf hc s ctl hs hdom hdurr hctl es u hr
  have hstepEq : M.step p_guess h =
      CStep (elaborateText p_guess) (Decl.ofText p_guess) h := by
    simp only [CodeModel.step, CodeModel.decl, guess_code_eq hE]
  rw [hstepEq] at hr
  have hinit : InvGuessFree ⟨s, ctl, fun _ => 0, []⟩ :=
    invGuessFree_init hE hs hdom (hdurr.trans pGuess_text.2.2.2.2) hctl
  have hstable : h.stableHw = true := hrows.1 29 (by
    rw [pGuess_rowsOf hE]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))))))
  obtain ⟨-, -, hallowed⟩ := guess_class_reaches hf hc hstable hinit hr
  have hcells0 : ∀ l, s.cells l = none := fun l => congrFun hs.1 l
  have hdisj : DisjointRun s (emitted CEv.emit es) := by
    refine ⟨fun n _ b cell hcell => ?_, fun n _ b b' cell cell' hb _ => ?_⟩
    · have hnone := cells_none_after_gen (init := s) (run := (emitted CEv.emit es).take n) hcells0 (by
        intro s r hr hcell l
        rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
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
        rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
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
  have hdev : ∀ c, deviceCtx p_guess c = false := by
    intro c
    show (devicesOfText p_guess).any (fun dv => dv.2.1 == c) = false
    have hd : devicesOfText p_guess = [] := by
      simp only [devicesOfText, pGuess_text.1, pGuessD]
      rfl
    rw [hd]
    rfl
  exact aGuaranteesFrom_of_allowed_gen
    (fun hr => guessFree_ne_access hr) (fun hr => guessFree_ne_wrap hr)
    (fun hr => guessFree_ne_ctEq hr) (fun hr => guessFree_ne_crypto hr)
    (fun hr => guessFree_ne_erase hr) (fun hr => guessFree_ne_lockAcquire hr)
    (fun hr => guessFree_ne_lockWait hr) (fun hr => guessFree_ne_lockRelease hr)
    (fun hr => guessFree_ne_require hr) (fun hr => guessFree_ne_switchDomain hr)
    (fun hr => guessFree_ne_grant hr) (fun hr => guessFree_ne_share hr)
    (fun hr => guessFree_ne_spawn hr) (fun hr => guessFree_ne_preempt hr)
    (fun hr => guessFree_ne_join hr) (fun hr => guessFree_ne_devWrite hr)
    (fun hr => guessFree_ne_alloc hr) (fun hr => guessFree_ne_sendAuth hr)
    (fun hr => guessFree_capUsed_none hr) (fun hr => guessFree_capEnded_none hr)
    (fun hr => guessFree_not_writesMem hr)
    (fun s r hr => guess_at1 s r hr) (fun s r hr => guess_at2 hdev s r hr)
    (fun d => guess_decl_budget_none d) (fun d => guess_decl_memLimit_none d)
    (fun l => guess_decl_holdLimit_none l) (fun w => guess_decl_recover_true w)
    (fun ch => guess_decl_protocol_none ch)
    hallowed (guess_memorySafe_free hf hc hstable hinit hr) (guess_askOnce_free hf hc hstable hinit hr)
    (guess_askProv_free hf hc hstable hinit hr) (guess_leakFree_free hf hc hstable hinit hr) hdisj
    (allSteps_allowed_gen hallowed (by
      intro s r hr
      rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | rfl | ⟨c, d, rfl⟩ <;> exact True.intro))
    (allSteps_allowed_gen hallowed (by
      intro s r hr
      rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | rfl | ⟨c, d, rfl⟩ <;> exact True.intro))
    (allSteps_allowed_gen hallowed (by
      intro s r hr
      rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | rfl | ⟨c, d, rfl⟩ <;> exact True.intro))
    (allSteps_allowed_gen hallowed (by
      intro s r hr
      rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | rfl | ⟨c, d, rfl⟩ <;> exact True.intro))
    (allSteps_allowed_gen hallowed (by
      intro s r hr
      rcases hr with ⟨q, -, rfl⟩ | ⟨v, rfl⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | rfl | ⟨c, d, rfl⟩ <;> exact True.intro))

/-- The canonical A guarantees conjunct at `p_guess`, from the free-start theorem. -/
theorem k3m1_guess_aGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_guess h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_guess h) (M.init p_guess) es u →
    M.AGuarantees p_guess h es :=
  fun h hrows hf hc {es u} hr =>
    aGuarantees_of_free (k3m1_guess_aGuaranteesFree hE h hrows hf hc) hr

end Gabbro.Core.Goal.M1.Ac
