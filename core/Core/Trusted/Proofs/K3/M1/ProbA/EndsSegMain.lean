module

public import Core.Trusted.Proofs.K3.M1.ProbA.EndsSegRecv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The segment invariant along arbitrary adversary histories at `p_ends`:
  the receive case and the induction over reached histories.
-/

/-- The random weights of `p_ends`: question `0` is a fair coin, others none. -/
theorem ends_decl_random_cases : ∀ q, (Decl.ofText p_ends).random q =
    if q = 0 then [1, 1] else [] := by
  intro q
  by_cases hq : q = 0
  · subst hq
    simp only [if_pos rfl]
    exact pEnds_decl.2
  · simp only [if_neg hq]
    simp only [p_ends, decl_random_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
    simp only [pEndsD, List.foldl_cons, List.foldl_nil]
    rw [if_neg (show ¬((0 : Nat) = q) from fun h => hq h.symm)]

/-- The segment invariant along every history an adversary reaches at
    `p_ends`. -/
theorem ends_segInv {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hf : hw.faults = false) (hc : hw.cpuFaults = false) {A : Adversary}
    (hValid : A.Valid (M.code p_ends) (M.decl p_ends) hw (M.init p_ends))
    (hOnce : A.OncePerAsk (M.decl p_ends) (M.init p_ends)) :
    ∀ {h : List Choice}, Reached (M.decl p_ends) (M.init p_ends) A h →
      EndsSegInv (M.init p_ends) h := by
  have hValid' : A.Valid (elaborateText p_ends) (Decl.ofText p_ends) hw (M.init p_ends) := by
    rw [ends_code_eq hE] at hValid
    exact hValid
  intro h hr
  induction hr with
  | nil =>
    have hinv0 := invEnds_init hE
    have hpc0 : ((M.init p_ends).ctl 0).pc = 2 := by
      have h1 : (M.init p_ends).ctl 0 = Ctl.init (elaborateText p_ends) 0 := by
        simp only [CodeModel.init, ends_code_eq hE, codeInit]
      rw [h1]
      show (Ctl.init (elaborateText p_ends) 0).pc = 2
      simp only [Ctl.init, ends_entry_elab]
    refine ⟨hinv0, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hpc
      exact absurd (hpc0.symm.trans hpc) (by omega)
    · intro hpc
      exact absurd (hpc0.symm.trans hpc) (by omega)
    · intro hpc
      exact absurd (hpc0.symm.trans hpc) (by omega)
    · intro hpc
      exact absurd (hpc0.symm.trans hpc.1) (by omega)
    · intro hpc
      exact absurd (hpc0.symm.trans hpc.1) (by omega)
    · intro _
      exact ⟨rfl, rfl⟩
    · intro hend
      obtain ⟨-, -, -, -, -, hphase0⟩ := hinv0
      rcases hphase0 with ⟨-, -, -, hend0, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
        ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
        ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, hend0, -⟩
      · change (M.init p_ends).ref.ended 0 = true at hend
        rw [hend0] at hend
        cases hend
      · exact absurd (hpc0.symm.trans hpc) (by omega)
      · exact absurd (hpc0.symm.trans hpc) (by omega)
      · exact absurd (hpc0.symm.trans hpc) (by omega)
      · exact absurd (hpc0.symm.trans hpc) (by omega)
      · exact absurd (hpc0.symm.trans hpc) (by omega)
      · exact absurd (hpc0.symm.trans hpc) (by omega)
      · exact absurd (hpc0.symm.trans hpc) (by omega)
      · exact absurd (hpc0.symm.trans hpc) (by omega)
    · intro ch' hmem
      cases hmem
    · exact Nat.zero_le 1
    · exact Nat.zero_le 1
  | @step h0 d hd hr ih =>
    obtain ⟨hinv0, hpc2acts, hpc3acts, hpc4acts, hpc5acts, hpc6actsF, hpc6actsT, hpc2new,
      hendMem, hnoPre, hasksLe, hrecvsLe⟩ := ih
    by_cases hby : ∃ ch ∈ h0, ch.byHardware
    · simp only [EndsSegInv, beforeHw_append_of_byHw_mem hby]
      exact ⟨hinv0, hpc2acts, hpc3acts, hpc4acts, hpc5acts, hpc6actsF, hpc6actsT, hpc2new,
        hendMem, hnoPre, hasksLe, hrecvsLe⟩
    · have hnone : ∀ ch ∈ h0, ¬ ch.byHardware := fun ch hch hchby => hby ⟨ch, hch, hchby⟩
      have hseg0 : beforeHw h0 = h0 := beforeHw_eq_of_none hnone
      rw [hseg0] at hinv0 hpc2acts hpc3acts hpc4acts hpc5acts hpc6actsF hpc6actsT hpc2new hendMem hnoPre hasksLe hrecvsLe
      have hinv0' : InvEnds (lastState (M.init p_ends) h0) := hinv0
      cases hrnd : randomDraw (Decl.ofText p_ends) (A h0).1 with
      | none =>
        have hstep0 := hValid' h0 d hr hd
        have hwd : withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h0) (A h0) d =
            A h0 := by
          simp only [withDraw, hrnd]
        rw [hwd] at hstep0
        simp only [CodeModel.decl, hrnd, Option.map_none]
        by_cases hbych : (A h0).byHardware
        · simp only [EndsSegInv, beforeHw_append_of_byHw_choice hnone hbych, hseg0]
          exact ⟨hinv0, hpc2acts, hpc3acts, hpc4acts, hpc5acts, hpc6actsF, hpc6actsT, hpc2new,
            hendMem, hnoPre, hasksLe, hrecvsLe⟩
        · rcases hstep0 with hCStep | ⟨hve1, hve2⟩
          · -- a step of machine A at the segment state
            have hclass := ends_class hf hc hinv0 hCStep
            cases hAh1 : (A h0).1 with
            | none =>
              cases hCStep
            | some ev =>
              cases ev with
              | act c r vv d' cell w rd =>
                cases hCStep with
                | act hfin hout hstarted hended hinstr hexec =>
                  have hc0 : c = 0 := started_eq_zero_core hinv0.1 hstarted
                  subst hc0
                  rw [← Prod.eta (A h0), hAh1]
                  exact endsSegInv_act hf hc ⟨hinv0, hpc2acts, hpc3acts, hpc4acts, hpc5acts,
                    hpc6actsF, hpc6actsT, hpc2new, hendMem, hnoPre, hasksLe, hrecvsLe⟩ hseg0
                    hCStep
              | env r =>
                cases r with
                | recv c m =>
                  cases hCStep with
                  | env hfin hout =>
                    have hstarted : (lastState (M.init p_ends) h0).ref.started c = true := hout.1
                    have hc0 : c = 0 := started_eq_zero_core hinv0.1 hstarted
                    subst hc0
                    have hl : m.label = 0 := by
                      have hlab : m.label = (Decl.ofText p_ends).qlabel m.qid := hout.2.1
                      rw [ends_decl_qlabel] at hlab
                      exact hlab
                    have hp : m.payload < 2 ^ 64 := hout.2.2
                    have hOnceQ : m.qid = 0 → recvsBy 0 0 h0 < asksBy 0 0 h0 := by
                      intro hq0
                      simp only [hAh1, randomDraw, hq0, ends_decl_random_cases, ↓reduceIte] at hrnd
                    rw [← Prod.eta (A h0), hAh1]
                    exact endsSegInv_recv hf hc ⟨hinv0, hpc2acts, hpc3acts, hpc4acts, hpc5acts,
                      hpc6actsF, hpc6actsT, hpc2new, hendMem, hnoPre, hasksLe, hrecvsLe⟩ hseg0
                      hl hp hCStep hOnceQ
                | crash =>
                  exact absurd (show Choice.byHardware (A h0) from by
                    simp only [Choice.byHardware, hAh1]) hbych
                | writeBack l =>
                  cases hCStep with
                  | env hfin hout =>
                    have hclause := hclass.2.2.2.1 l (by rw [hAh1])
                    have happend : beforeHw (h0 ++ [A h0]) = h0 ++ [A h0] := by
                      rw [beforeHw_append_of_none hnone hbych, hseg0]
                    refine endsSegInv_transport ⟨hinv0, hpc2acts, hpc3acts, hpc4acts, hpc5acts,
                      hpc6actsF, hpc6actsT, hpc2new, hendMem, hnoPre, hasksLe, hrecvsLe⟩ hseg0
                      hclause.1 hclause.2.1 hclause.2.2 hclass.1 ?_ ?_ ?_ ?_ happend
                    · rw [actsCount_append]
                      simp only [hAh1, ↓reduceIte, add_zero]
                    · rw [asksBy_append]
                      simp only [hAh1, CEv.emit, List.countP_cons, List.countP_nil, ↓reduceIte,
                        Bool.false_eq_true, add_zero]
                    · rw [recvsBy_append]
                      simp only [hAh1, CEv.emit, List.countP_cons, List.countP_nil, ↓reduceIte,
                        Bool.false_eq_true, add_zero]
                    · intro x y vv' d' cell' w' rd' hcon
                      rw [hAh1] at hcon
                      cases hcon
                | fault l v =>
                  cases hCStep with
                  | env hfin hout =>
                    have hf2 : hw.faults = true := hout.1
                    rw [hf] at hf2
                    cases hf2
                | access c cap ev au dur =>
                  cases hCStep with
                  | env hfin hout =>
                    have h1 : (Decl.ofText p_ends).outside c = true := hout.1
                    rw [ends_decl_outside] at h1
                    cases h1
                | alloc c base size label kind purpose dur layout exec =>
                  cases hCStep with
                  | env hfin hout =>
                    have h1 : (Decl.ofText p_ends).outside c = true := hout.1
                    rw [ends_decl_outside] at h1
                    cases h1
                | grant c d' cap au =>
                  cases hCStep with
                  | env hfin hout =>
                    have h1 : (Decl.ofText p_ends).outside c = true := hout.1
                    rw [ends_decl_outside] at h1
                    cases h1
                | share c d' cap =>
                  cases hCStep with
                  | env hfin hout =>
                    have h1 : (Decl.ofText p_ends).outside c = true := hout.1
                    rw [ends_decl_outside] at h1
                    cases h1
                | free k =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | send c m ch rel au =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | quarantine c via =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | endCtx c =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | spawn c c' dom =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | join c c' =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | switchDomain c dom =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | clockRead c v =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | crypto c key nonce purpose algo dur =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | wrap c key dest =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | lockAcquire c l rank =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | lockRelease c l =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | ask c q =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | ctEq c a b dur =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | protect c via =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | fence c order =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | revoke c via =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | erase c via =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | mark c p =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | require c p =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | persist c via =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | clause c holds =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | lockWait c l =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | tick c dur rd =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | touch c cell w =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | spec c pc n cell w sc ds =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | noise cell w =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | glitch c pc r' v cap =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | preempt c c' =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
                | allocFail c size label kind purpose dur layout exec =>
                  cases hCStep with
                  | env hfin hout =>
                    simp only [OutsideStep] at hout
              | spec c pc n cell w sc ds =>
                cases hCStep with
                | spec hfin hout hstarted hended hpcEq hwin htrans =>
                  have hc0 : c = 0 := started_eq_zero_core hinv0.1 hstarted
                  subst hc0
                  have hclause := hclass.2.2.2.2.1 c pc n cell w sc ds (by rw [hAh1])
                  have happend : beforeHw (h0 ++ [A h0]) = h0 ++ [A h0] := by
                    rw [beforeHw_append_of_none hnone hbych, hseg0]
                  refine endsSegInv_transport ⟨hinv0, hpc2acts, hpc3acts, hpc4acts, hpc5acts,
                    hpc6actsF, hpc6actsT, hpc2new, hendMem, hnoPre, hasksLe, hrecvsLe⟩ hseg0
                    hclause.1 hclause.2.1 hclause.2.2 hclass.1 ?_ ?_ ?_ ?_ happend
                  · rw [actsCount_append]
                    simp only [hAh1, ↓reduceIte, add_zero]
                  · rw [asksBy_append]
                    simp only [hAh1, CEv.emit, List.countP_cons, List.countP_nil, ↓reduceIte,
                      Bool.false_eq_true, add_zero]
                  · rw [recvsBy_append]
                    simp only [hAh1, CEv.emit, List.countP_cons, List.countP_nil, ↓reduceIte,
                      Bool.false_eq_true, add_zero]
                  · intro x y vv' d' cell' w' rd' hcon
                    rw [hAh1] at hcon
                    cases hcon
              | noise cell w =>
                cases hCStep with
                | noise hfin htouches =>
                  have hclause := hclass.2.2.2.2.2 cell w (by rw [hAh1])
                  have happend : beforeHw (h0 ++ [A h0]) = h0 ++ [A h0] := by
                    rw [beforeHw_append_of_none hnone hbych, hseg0]
                  refine endsSegInv_transport ⟨hinv0, hpc2acts, hpc3acts, hpc4acts, hpc5acts,
                    hpc6actsF, hpc6actsT, hpc2new, hendMem, hnoPre, hasksLe, hrecvsLe⟩ hseg0
                    hclause.1 hclause.2.1 hclause.2.2 hclass.1 ?_ ?_ ?_ ?_ happend
                  · rw [actsCount_append]
                    simp only [hAh1, ↓reduceIte, add_zero]
                  · rw [asksBy_append]
                    simp only [hAh1, CEv.emit, List.countP_cons, List.countP_nil, ↓reduceIte,
                      Bool.false_eq_true, add_zero]
                  · rw [recvsBy_append]
                    simp only [hAh1, CEv.emit, List.countP_cons, List.countP_nil, ↓reduceIte,
                      Bool.false_eq_true, add_zero]
                  · intro x y vv' d' cell' w' rd' hcon
                    rw [hAh1] at hcon
                    cases hcon
              | glitch c pc r' v cap =>
                cases hCStep with
                | glitch hfin hcpu hout hstarted hended =>
                  rw [hc] at hcpu
                  cases hcpu
          · -- waiting
            have happend : beforeHw (h0 ++ [A h0]) = h0 ++ [A h0] := by
              rw [beforeHw_append_of_none hnone hbych, hseg0]
            have hInvW : InvEnds (A h0).2 := by
              rw [hve2]
              exact hinv0
            refine endsSegInv_transport ⟨hinv0, hpc2acts, hpc3acts, hpc4acts, hpc5acts,
              hpc6actsF, hpc6actsT, hpc2new, hendMem, hnoPre, hasksLe, hrecvsLe⟩ hseg0
              (by rw [hve2]) (by rw [hve2]) (by rw [hve2]) hInvW ?_ ?_ ?_ ?_ happend
            · rw [actsCount_append, hve1]
              simp only [add_zero]
            · rw [asksBy_append, hve1]
              simp only [CEv.emit, List.countP_nil, add_zero]
            · rw [recvsBy_append, hve1]
              simp only [CEv.emit, List.countP_nil, add_zero]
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
                by_cases hrw : (Decl.ofText p_ends).random m'.qid = []
                · rw [if_pos hrw] at hrnd
                  cases hrnd
                · rw [if_neg hrw] at hrnd
                  simp only [Option.some.injEq, Prod.mk.injEq] at hrnd
                  obtain ⟨rfl, rfl, hrw2⟩ := hrnd
                  have hmq : m'.qid = 0 := by
                    by_contra hq
                    have hrl : (Decl.ofText p_ends).random m'.qid = [] := by
                      rw [ends_decl_random_cases, if_neg hq]
                    exact hrw hrl
                  refine ⟨rfl, hmq, ?_⟩
                  rw [← hrw2, hmq, ends_decl_random_cases]
                  simp only [if_pos rfl]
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
        have hrnd2 : (randomDraw (Decl.ofText p_ends) (A h0).1).map (fun r => r.2.2) =
            some [1, 1] := by
          simp only [hA1, randomDraw, hmq, ends_decl_random_cases, ↓reduceIte, Option.map_some, List.cons_ne_nil]
        have hd1 : d < 2 := (hd [1, 1] hrnd2).1
        have hchEq : withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h0) (A h0) d =
            recvChoice (lastState (M.init p_ends) h0) c { m with payload := d } := by
          simp only [withDraw, hA1, randomDraw, hmq, ends_decl_random_cases, ↓reduceIte,
            recvChoice, hws]
        have hstep0 := hValid' h0 d hr hd
        simp only [CodeModel.decl, hrnd, Option.map_some]
        rw [hchEq] at hstep0 ⊢
        rcases hstep0 with hCStep | ⟨hve1, hve2⟩
        · cases hCStep with
          | env hfin hout =>
            have hstarted : (lastState (M.init p_ends) h0).ref.started c = true := hout.1
            have hc0 : c = 0 := started_eq_zero_core hinv0.1 hstarted
            subst hc0
            have hl : ({ m with payload := d } : Msg).label = 0 := by
              have hlab : ({ m with payload := d } : Msg).label =
                  (Decl.ofText p_ends).qlabel ({ m with payload := d } : Msg).qid := hout.2.1
              rw [ends_decl_qlabel] at hlab
              exact hlab
            have hp : ({ m with payload := d } : Msg).payload < 2 ^ 64 := by
              show d < 2 ^ 64
              omega
            have hOnceQ : ({ m with payload := d } : Msg).qid = 0 →
                recvsBy 0 0 h0 < asksBy 0 0 h0 := by
              intro hq0
              have hrndEq : randomDraw (Decl.ofText p_ends) (A h0).1 = some (0, m, [1, 1]) := by
                simp only [hA1, randomDraw, hmq, ends_decl_random_cases, ↓reduceIte]
              have hlt := hOnce h0 0 m [1, 1] hr hrndEq
              rwa [hmq] at hlt
            exact endsSegInv_recv hf hc ⟨hinv0, hpc2acts, hpc3acts, hpc4acts, hpc5acts,
              hpc6actsF, hpc6actsT, hpc2new, hendMem, hnoPre, hasksLe, hrecvsLe⟩ hseg0
              hl hp hCStep hOnceQ
        · simp only [recvChoice] at hve1
          cases hve1

end Gabbro.Core.Goal.M1
