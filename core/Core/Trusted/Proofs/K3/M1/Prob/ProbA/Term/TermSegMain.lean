module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Term.TermSeg
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The segment invariant along every history an adversary reaches at
  `p_term`, by induction on the reached history: a hardware choice freezes
  the segment, a draw is a receive, and every other step is classified by
  the step classification at `p_term`.
-/

/-- The random weights of `p_term`: question `0` is a fair coin. -/
theorem term_decl_random_cases : ∀ q, (Decl.ofText p_term).random q =
    if q = 0 then [1, 1] else [] := by
  intro q
  by_cases hq : q = 0
  · subst hq
    simp only [if_true]
    exact pTerm_decl.2.2
  · simp only [if_neg hq]
    simp only [p_term, decl_random_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne]
    simp only [pTermD, List.foldl_cons, List.foldl_nil]
    rw [if_neg (show ¬((0 : Nat) = q) from fun h => hq h.symm)]

/-- The segment invariant along every history an adversary reaches at
    `p_term`. -/
theorem term_segInv {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hf : hw.faults = false) (hc : hw.cpuFaults = false) {A : Adversary}
    (hValid : A.ValidF true (M.code p_term) (M.decl p_term) hw (M.init p_term)) :
    ∀ {h : List Choice}, ReachedF true (M.decl p_term) (M.init p_term) A h →
      TermSegInv (M.init p_term) h := by
  have hValid' : A.ValidF true (elaborateText p_term) (Decl.ofText p_term) hw (M.init p_term) := by
    rw [term_code_eq hE] at hValid
    exact hValid
  intro h hr
  induction hr with
  | nil =>
    have hinv0 := termInv_init hE
    have hpc0 : ((M.init p_term).ctl 0).pc = 7 := by
      have h1 : (M.init p_term).ctl 0 = Ctl.init (elaborateText p_term) 0 := by
        simp only [CodeModel.init, term_code_eq hE, codeInit]
      rw [h1]
      show (Ctl.init (elaborateText p_term) 0).pc = 7
      simp only [Ctl.init, term_entry_elab]
    have hend0 : (M.init p_term).ref.ended 0 = false := by
      obtain ⟨-, -, -, -, -, hphase0⟩ := hinv0
      rcases hphase0 with ⟨-, -, -, hend0, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
        ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
        ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
        ⟨hpc, -, -, -, -⟩
      · exact hend0
      · exact absurd (hpc0.symm.trans hpc) (by omega)
      · exact absurd (hpc0.symm.trans hpc) (by omega)
      · exact absurd (hpc0.symm.trans hpc) (by omega)
      · exact absurd (hpc0.symm.trans hpc) (by omega)
      · exact absurd (hpc0.symm.trans hpc) (by omega)
      · exact absurd (hpc0.symm.trans hpc) (by omega)
      · exact absurd (hpc0.symm.trans hpc) (by omega)
      · exact absurd (hpc0.symm.trans hpc) (by omega)
      · exact absurd (hpc0.symm.trans hpc) (by omega)
      · exact absurd (hpc0.symm.trans hpc) (by omega)
      · exact absurd (hpc0.symm.trans hpc) (by omega)
    refine ⟨hinv0, ?_, ?_, ?_⟩
    · simp only [beforeHw, List.takeWhile_nil, lastState, List.getLast?_nil,
        Option.map_none, Option.getD_none, actsCount, List.filter_nil, List.length_nil]
      rw [termRem_pc3 hend0 hpc0]
    · intro hend
      simp only [beforeHw, List.takeWhile_nil, lastState, List.getLast?_nil,
        Option.map_none, Option.getD_none] at hend
      rw [hend0] at hend
      cases hend
    · intro ch' hmem
      cases hmem
  | @step h0 d hd hr ih =>
    have ih' := ih
    obtain ⟨hinv0, hbound, hendMem, hnoPre⟩ := ih
    by_cases hby : ∃ ch ∈ h0, ch.byHardware
    · simp only [TermSegInv, beforeHw_append_of_byHw_mem hby]
      exact ⟨hinv0, hbound, hendMem, hnoPre⟩
    · have hnone : ∀ ch ∈ h0, ¬ ch.byHardware := fun ch hch hchby => hby ⟨ch, hch, hchby⟩
      have hseg0 : beforeHw h0 = h0 := beforeHw_eq_of_none hnone
      rw [hseg0] at hinv0 hbound hendMem hnoPre
      have hinv0' : TermInv (lastState (M.init p_term) h0) := hinv0
      cases hrnd : randomDraw (Decl.ofText p_term) (A h0).1 with
      | none =>
        have hstep0 := hValid' h0 d hr hd
        have hwd : withDraw (Decl.ofText p_term) (lastState (M.init p_term) h0) (A h0) d =
            A h0 := by
          simp only [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, withDraw, hrnd]
        simp only [withDrawF] at hstep0
        rw [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, hwd] at hstep0
        simp only [CodeModel.decl, rndF, hrnd, Option.map_none]
        by_cases hbych : (A h0).byHardware
        · simp only [TermSegInv, beforeHw_append_of_byHw_choice hnone hbych, hseg0]
          exact ⟨hinv0, hbound, hendMem, hnoPre⟩
        · rcases hstep0 with hCStep | ⟨hve1, hve2⟩
          · have hclass := term_class hf hc hinv0 hCStep
            obtain ⟨e0, s0, hA0eq⟩ : ∃ e0 s0, A h0 = (e0, s0) :=
              ⟨(A h0).1, (A h0).2, (Prod.eta (A h0)).symm⟩
            rw [hA0eq] at hCStep hclass hrnd hbych ⊢
            cases e0 with
            | none =>
              cases hCStep
            | some ev =>
              cases ev with
              | act c r vv d' cell w rd =>
                cases hCStep with
                | act hfin hout hstarted hended hinstr hexec =>
                  have hc0 : c = 0 := started_eq_zero_core hinv0.1 hstarted
                  subst hc0
                  exact termSegInv_act hf hc ih' hseg0
                    (CStep.act hfin hout hstarted hended hinstr hexec)
              | env r =>
                cases r with
                | recv c m =>
                  cases hCStep with
                  | env hout =>
                    have hstarted : (lastState (M.init p_term) h0).ref.started c = true :=
                      hout.1
                    have hc0 : c = 0 := started_eq_zero_core hinv0.1 hstarted
                    subst hc0
                    have hclause := hclass.2.2.1 m rfl
                    refine termSegInv_transport ih' hseg0
                      hclause.1 hclause.2.1 hclass.1 ?_ ?_
                      (by rw [beforeHw_append_of_none hnone hbych, hseg0])
                    · rw [actsCount_append]
                      simp only [↓reduceIte, add_zero]
                    · intro x y vv' d' cell' w' rd' hcon
                      cases hcon
                | crash =>
                  exact absurd (show Choice.byHardware (some (.env .crash), s0) from by
                    simp only [Choice.byHardware]) hbych
                | writeBack l =>
                  cases hCStep with
                  | env hout =>
                    have hclause := hclass.2.2.2.1 l rfl
                    refine termSegInv_transport ih' hseg0
                      hclause.1 hclause.2.1 hclass.1 ?_ ?_
                      (by rw [beforeHw_append_of_none hnone hbych, hseg0])
                    · rw [actsCount_append]
                      simp only [↓reduceIte, add_zero]
                    · intro x y vv' d' cell' w' rd' hcon
                      cases hcon
                | fault l v =>
                  cases hCStep with
                  | env hout =>
                    have hf2 : hw.faults = true := hout.1
                    rw [hf] at hf2
                    cases hf2
                | access c cap ev au dur =>
                  cases hCStep with
                  | env hout =>
                    have h1 : (Decl.ofText p_term).outside c = true := hout.1
                    rw [term_decl_outside] at h1
                    cases h1
                | alloc c base size label kind purpose dur layout exec shp =>
                  cases hCStep with
                  | env hout =>
                    have h1 : (Decl.ofText p_term).outside c = true := hout.1
                    rw [term_decl_outside] at h1
                    cases h1
                | grant c d' cap au =>
                  cases hCStep with
                  | env hout =>
                    have h1 : (Decl.ofText p_term).outside c = true := hout.1
                    rw [term_decl_outside] at h1
                    cases h1
                | share c d' cap =>
                  cases hCStep with
                  | env hout =>
                    have h1 : (Decl.ofText p_term).outside c = true := hout.1
                    rw [term_decl_outside] at h1
                    cases h1
                | _ =>
                  cases hCStep with
                  | env hout =>
                    simp only [OutsideStep] at hout <;> first
                      | (rw [term_decl_outside] at hout; first | cases hout.1 | cases hout)
                      | (obtain ⟨c, ev, hm, -⟩ := hout.2
                         have hpend : (lastState (M.init p_term) h0).ref.devPending = [] :=
                           hinv0.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                         rw [hpend] at hm
                         cases hm)
              | spec c pc n cell w sc ds =>
                cases hCStep with
                | spec hfin hout hstarted hended hpcEq hwin htrans =>
                  have hc0 : c = 0 := started_eq_zero_core hinv0.1 hstarted
                  subst hc0
                  have hclause := hclass.2.2.2.2.1 0 pc n
                    (hw.timingCell ((lastState (M.init p_term) h0).ref.dom 0)) w sc ds rfl
                  refine termSegInv_transport ih' hseg0
                    hclause.1 hclause.2.1 hclass.1 ?_ ?_
                    (by rw [beforeHw_append_of_none hnone hbych, hseg0])
                  · rw [actsCount_append]
                    simp only [↓reduceIte, add_zero]
                  · intro x y vv' d' cell' w' rd' hcon
                    cases hcon
              | noise cell w =>
                cases hCStep with
                | noise htouches =>
                  have hclause := hclass.2.2.2.2.2 cell w rfl
                  refine termSegInv_transport ih' hseg0
                    hclause.1 hclause.2.1 hclass.1 ?_ ?_
                    (by rw [beforeHw_append_of_none hnone hbych, hseg0])
                  · rw [actsCount_append]
                    simp only [↓reduceIte, add_zero]
                  · intro x y vv' d' cell' w' rd' hcon
                    cases hcon
              | glitch c pc r' v cap =>
                cases hCStep with
                | glitch hfin hcpu hout hstarted hended =>
                  rw [hc] at hcpu
                  cases hcpu
          · have happend : beforeHw (h0 ++ [A h0]) = h0 ++ [A h0] := by
              rw [beforeHw_append_of_none hnone hbych, hseg0]
            have hInvW : TermInv (A h0).2 := by
              rw [hve2]
              exact hinv0
            refine termSegInv_transport ih' hseg0
              (by rw [hve2]) (by rw [hve2]) hInvW ?_ ?_ happend
            · rw [actsCount_append, hve1]
              simp only [add_zero]
            · intro x y vv' d' cell' w' rd' hcon
              rw [hve1] at hcon
              cases hcon
      | some x =>
        obtain ⟨c, m, ws⟩ := x
        have hform : (A h0).1 = some (.env (.recv c m)) ∧ m.qid = 0 ∧ ws = [1, 1] := by
          cases h1 : (A h0).1 with
          | none =>
            rw [h1] at hrnd
            cases hrnd
          | some ev =>
            cases ev with
            | env r =>
              cases r with
              | recv c' m' =>
                simp only [h1, randomDraw] at hrnd
                by_cases hrw : (Decl.ofText p_term).random m'.qid = []
                · rw [if_pos hrw] at hrnd
                  cases hrnd
                · rw [if_neg hrw] at hrnd
                  simp only [Option.some.injEq, Prod.mk.injEq] at hrnd
                  obtain ⟨rfl, rfl, hrw2⟩ := hrnd
                  have hmq : m'.qid = 0 := by
                    by_contra hq
                    have hrl : (Decl.ofText p_term).random m'.qid = [] := by
                      rw [term_decl_random_cases, if_neg hq]
                    exact hrw hrl
                  refine ⟨rfl, hmq, ?_⟩
                  rw [← hrw2, hmq, term_decl_random_cases]
                  simp only [if_true]
              | _ =>
                simp only [h1, randomDraw] at hrnd
                cases hrnd
            | act c' r vv d' cell w rd =>
              simp only [h1, randomDraw] at hrnd
              cases hrnd
            | spec c' pc n cell w sc ds =>
              simp only [h1, randomDraw] at hrnd
              cases hrnd
            | noise cell w =>
              simp only [h1, randomDraw] at hrnd
              cases hrnd
            | glitch c' pc r' v cap =>
              simp only [h1, randomDraw] at hrnd
              cases hrnd
        obtain ⟨hA1, hmq, hws⟩ := hform
        have hchEq : withDraw (Decl.ofText p_term) (lastState (M.init p_term) h0) (A h0) d =
            recvChoice (lastState (M.init p_term) h0) c { m with payload := d } := by
          simp only [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, withDraw, hA1, randomDraw, hmq, term_decl_random_cases, ↓reduceIte,
            List.cons_ne_nil 1 [1], recvChoice, hws]
        have hstep0 := hValid' h0 d hr hd
        simp only [withDrawF] at hstep0
        simp only [CodeModel.decl, rndF, hrnd, Option.map_some]
        rw [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, hchEq] at hstep0
        rw [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, hchEq]
        rcases hstep0 with hCStep | ⟨hve1, hve2⟩
        · cases hCStep with
          | env hout =>
            have hstarted : (lastState (M.init p_term) h0).ref.started c = true := hout.1
            have hc0 : c = 0 := started_eq_zero_core hinv0.1 hstarted
            subst hc0
            have hclass := term_class hf hc hinv0' (CStep.env hout)
            have hclause := hclass.2.2.1 ({ m with payload := d }) rfl
            refine termSegInv_transport ih' hseg0
              hclause.1 hclause.2.1 hclass.1 ?_ ?_ ?_
            · rw [actsCount_append]
              simp only [recvChoice, ↓reduceIte, add_zero]
            · intro x y vv' d' cell' w' rd' hcon
              simp only [recvChoice] at hcon
              cases hcon
            · have hnb : ¬ (recvChoice (lastState (M.init p_term) h0) 0
                  { m with payload := d }).byHardware := by
                simp only [recvChoice, Choice.byHardware, Bool.false_eq_true,
                  not_false_eq_true]
              rw [beforeHw_append_of_none hnone hnb, hseg0]
        · simp only [recvChoice] at hve1
          cases hve1

end Gabbro.Core.Goal.M1
