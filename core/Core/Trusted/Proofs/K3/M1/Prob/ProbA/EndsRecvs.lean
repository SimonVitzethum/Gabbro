module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsSegMain
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Received answers counted along a history at `p_ends`: before the first
  hardware choice, the number of receives of question `0` is the number of
  question-`0` answers in the segment state's received list.
-/

theorem countP_recv_emit_act {r : Option Step} {vv : Bool} {d cell w : Nat} {rd : Bool}
    (hr : r = none ∨ (∃ q, r = some (.ask 0 q)) ∨
      (∃ m ch rel au, r = some (.send 0 m ch rel au)) ∨ r = some (.endCtx 0)) :
    (CEv.emit (some (.act 0 r vv d cell w rd))).countP (fun st =>
      match st with
      | .recv c' m' => c' == 0 && m'.qid == 0
      | _ => false) = 0 := by
  rcases hr with rfl | ⟨q, rfl⟩ | ⟨m, ch, rel, au, rfl⟩ | rfl <;>
    simp only [CEv.emit, List.countP_cons, List.countP_nil, ↓reduceIte, Bool.false_eq_true,
      add_zero, Option.toList_none, Option.toList_some, List.cons_append, List.append_nil,
      List.nil_append]

/-- The receive count of the segment equals its question-`0` answers. -/
theorem recvsBy_beforeHw_eq {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hf : hw.faults = false) (hc : hw.cpuFaults = false) {A : Adversary}
    (hValid : A.ValidF true (M.code p_ends) (M.decl p_ends) hw (M.init p_ends))
    (hOnce : A.OncePerAskF true (M.decl p_ends) (M.init p_ends)) :
    ∀ {h : List Choice}, ReachedF true (M.decl p_ends) (M.init p_ends) A h →
      recvsBy 0 0 (beforeHw h) =
        ((lastState (M.init p_ends) (beforeHw h)).ref.received.filter
          (fun p => p.2.qid == 0)).length := by
  have hValid' : A.ValidF true (elaborateText p_ends) (Decl.ofText p_ends) hw (M.init p_ends) := by
    rw [ends_code_eq hE] at hValid
    exact hValid
  intro h hr
  induction hr with
  | nil => rfl
  | @step h0 d hd hr ih =>
    by_cases hby : ∃ ch ∈ h0, ch.byHardware
    · rw [beforeHw_append_of_byHw_mem hby]
      exact ih
    · have hnone : ∀ ch ∈ h0, ¬ ch.byHardware := fun ch hch hchby => hby ⟨ch, hch, hchby⟩
      have hseg0 : beforeHw h0 = h0 := beforeHw_eq_of_none hnone
      rw [hseg0] at ih
      have hinv0 := (ends_segInv hE hf hc hValid hOnce hr).1
      rw [hseg0] at hinv0
      cases hrnd : randomDraw (Decl.ofText p_ends) (A h0).1 with
      | none =>
        have hstep0 := hValid' h0 d hr hd
        have hwd : withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h0) (A h0) d =
            A h0 := by
          simp only [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, withDraw, hrnd]
        rw [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, hwd] at hstep0
        simp only [CodeModel.decl, rndF, hrnd, Option.map_none]
        by_cases hbych : (A h0).byHardware
        · rw [beforeHw_append_of_byHw_choice hnone hbych, hseg0]
          exact ih
        · have happend : beforeHw (h0 ++ [A h0]) = h0 ++ [A h0] := by
            rw [beforeHw_append_of_none hnone hbych, hseg0]
          have hlast : lastState (M.init p_ends) (h0 ++ [A h0]) = (A h0).2 := by
            simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
              Option.map_some, Option.getD_some]
          obtain ⟨e0, s0, hA0eq⟩ : ∃ e0 s0, A h0 = (e0, s0) :=
            ⟨(A h0).1, (A h0).2, (Prod.eta (A h0)).symm⟩
          rw [happend, hlast, hA0eq] at ⊢
          rw [hA0eq] at hstep0
          rcases hstep0 with hCStep | ⟨hve1, hve2⟩
          · cases e0 with
            | none =>
              cases hCStep
            | some ev =>
              cases ev with
              | act c r vv d' cell w rd =>
                cases hCStep with
                | act hfin hout hstarted hended hinstr hexec =>
                  have hc0 : c = 0 := started_eq_zero_core hinv0.1 hstarted
                  subst hc0
                  have hfacts := ends_act_facts hinv0 (CStep.act hfin hout hstarted hended
                    hinstr hexec)
                  rw [recvsBy_append]
                  show recvsBy 0 0 h0 + (CEv.emit (some (.act 0 r
                      (visibleTo (lastState (M.init p_ends) h0).ref r) (hw.dur _ _ _)
                      (hw.timingCell _) (hw.touch _ _ _) _))).countP (fun st =>
                      match st with
                      | .recv c' m' => c' == 0 && m'.qid == 0
                      | _ => false) = _
                  simp only [countP_recv_emit_act hfacts.1, add_zero]
                  rw [ih]
                  congr 1
                  cases hexec <;> exact rfl
              | env r =>
                cases r with
                | recv c m =>
                  cases hCStep with
                  | env hout =>
                    have hstarted : (lastState (M.init p_ends) h0).ref.started c = true := hout.1
                    have hc0 : c = 0 := started_eq_zero_core hinv0.1 hstarted
                    subst hc0
                    rw [recvsBy_append]
                    by_cases hq : m.qid = 0
                    · have hcount : (CEv.emit (some (.env (.recv 0 m)))).countP (fun st =>
                          match st with
                          | .recv c' m' => c' == 0 && m'.qid == 0
                          | _ => false) = 1 := by
                        simp only [CEv.emit, List.countP_cons, List.countP_nil, hq,
                          ↓reduceIte]
                        exact rfl
                      show recvsBy 0 0 h0 + (CEv.emit (some (.env (.recv 0 m)))).countP (fun st =>
                            match st with
                            | .recv c' m' => c' == 0 && m'.qid == 0
                            | _ => false) = _
                      rw [hcount]
                      rw [ih]
                      show ((lastState (M.init p_ends) h0).ref.received.filter
                          (fun p : Ctx × Msg => p.2.qid == 0)).length + 1 =
                        (((lastState (M.init p_ends) h0).ref.received ++
                          [((0, m) : Ctx × Msg)]).filter
                          (fun p : Ctx × Msg => p.2.qid == 0)).length
                      simp only [List.filter_append, List.length_append, List.filter_cons, hq,
                        show ((0 : Nat) == 0) = true from rfl, ↓reduceIte, List.filter_nil, List.length_cons, List.length_nil]
                    · have hcount : (CEv.emit (some (.env (.recv 0 m)))).countP (fun st =>
                          match st with
                          | .recv c' m' => c' == 0 && m'.qid == 0
                          | _ => false) = 0 := by
                        have hbeq : (m.qid == 0) = false := by
                          cases hb : (m.qid == 0) with
                          | false => rfl
                          | true => exact absurd (Nat.eq_of_beq_eq_true hb) hq
                        simp only [CEv.emit, hbeq, List.countP_cons, List.countP_nil,
                          ↓reduceIte, Bool.false_eq_true, Bool.and_false]
                      show recvsBy 0 0 h0 + (CEv.emit (some (.env (.recv 0 m)))).countP (fun st =>
                            match st with
                            | .recv c' m' => c' == 0 && m'.qid == 0
                            | _ => false) = _
                      rw [hcount, add_zero]
                      rw [ih]
                      show ((lastState (M.init p_ends) h0).ref.received.filter
                          (fun p : Ctx × Msg => p.2.qid == 0)).length =
                        (((lastState (M.init p_ends) h0).ref.received ++
                          [((0, m) : Ctx × Msg)]).filter
                          (fun p : Ctx × Msg => p.2.qid == 0)).length
                      have hbeq : (m.qid == 0) = false := by
                        cases hb : (m.qid == 0) with
                        | false => rfl
                        | true => exact absurd (Nat.eq_of_beq_eq_true hb) hq
                      simp only [List.filter_append, List.length_append, List.filter_cons, hbeq,
                        ↓reduceIte, Bool.false_eq_true, List.filter_nil, List.length_cons,
                        List.length_nil, add_zero]
                | crash =>
                  have hbych' : ¬ Choice.byHardware (some (.env .crash), s0) := by
                    rw [← hA0eq]
                    exact hbych
                  exact absurd (rfl : Choice.byHardware (some (.env .crash), s0) = true) hbych'
                | writeBack l =>
                  cases hCStep with
                  | env hout =>
                    rw [recvsBy_append]
                    simp only [CEv.emit, List.countP_cons, List.countP_nil, ↓reduceIte,
                      Bool.false_eq_true, add_zero]
                    rw [ih]
                    congr 1
                | fault l v =>
                  cases hCStep with
                  | env hout =>
                    have hf2 : hw.faults = true := hout.1
                    rw [hf] at hf2
                    cases hf2
                | access c cap ev au dur =>
                  cases hCStep with
                  | env hout =>
                    have h1 : (Decl.ofText p_ends).outside c = true := hout.1
                    rw [ends_decl_outside] at h1
                    cases h1
                | alloc c base size label kind purpose dur layout exec shp =>
                  cases hCStep with
                  | env hout =>
                    have h1 : (Decl.ofText p_ends).outside c = true := hout.1
                    rw [ends_decl_outside] at h1
                    cases h1
                | grant c d' cap au =>
                  cases hCStep with
                  | env hout =>
                    have h1 : (Decl.ofText p_ends).outside c = true := hout.1
                    rw [ends_decl_outside] at h1
                    cases h1
                | share c d' cap =>
                  cases hCStep with
                  | env hout =>
                    have h1 : (Decl.ofText p_ends).outside c = true := hout.1
                    rw [ends_decl_outside] at h1
                    cases h1
                | _ =>
                  cases hCStep with
                  | env hout =>
                    simp only [OutsideStep] at hout <;> first
                      | (rw [ends_decl_outside] at hout; first | cases hout.1 | cases hout)
                      | (obtain ⟨c, via, ev0, hm, -⟩ := hout.2
                         have hpend : (lastState (M.init p_ends) h0).ref.devPending = [] := hinv0.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                         rw [hpend] at hm
                         cases hm)
              | spec c pc n cell w sc ds =>
                cases hCStep with
                | spec hfin hout hstarted hended hpcEq hwin htrans =>
                  rw [recvsBy_append]
                  simp only [CEv.emit, List.countP_cons, List.countP_nil, ↓reduceIte,
                    Bool.false_eq_true, add_zero]
                  rw [ih]
                  congr 1
              | noise cell w =>
                cases hCStep with
                | noise htouches =>
                  rw [recvsBy_append]
                  simp only [CEv.emit, List.countP_cons, List.countP_nil, ↓reduceIte,
                    Bool.false_eq_true, add_zero]
                  rw [ih]
              | glitch c pc r' v cap =>
                cases hCStep with
                | glitch hfin hcpu hout hstarted hended =>
                  rw [hc] at hcpu
                  cases hcpu
          · rw [recvsBy_append, hve1]
            simp only [CEv.emit, List.countP_nil, add_zero]
            rw [show s0 = lastState (M.init p_ends) h0 from hve2, ih]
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
        have hrnd' : randomDraw (Decl.ofText p_ends) (A h0).1 = some (c, m, [1, 1]) := by
          simp only [hA1, randomDraw, hmq, ends_decl_random_cases, ↓reduceIte,
            show ¬(([1, 1] : List Nat) = []) from List.cons_ne_nil 1 [1], hws]
        have hstep0 := hValid' h0 d hr hd
        have hwd : withDraw (Decl.ofText p_ends) (lastState (M.init p_ends) h0) (A h0) d =
            recvChoice (lastState (M.init p_ends) h0) c { m with payload := d } := by
          simp only [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, withDraw, hA1, randomDraw, hmq, ends_decl_random_cases, ↓reduceIte,
            show ¬(([1, 1] : List Nat) = []) from List.cons_ne_nil 1 [1], recvChoice]
        rw [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, hwd] at hstep0
        simp only [CodeModel.decl, rndF, hrnd, Option.map_some]
        rw [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, hwd] at ⊢
        have hstep : CStep (elaborateText p_ends) (Decl.ofText p_ends) hw
            (lastState (M.init p_ends) h0) (some (.env (.recv c { m with payload := d })))
            (recvChoice (lastState (M.init p_ends) h0) c { m with payload := d }).2 := by
          rcases hstep0 with hCStep | ⟨hve1, hve2⟩
          · exact hCStep
          · simp only [recvChoice] at hve1
            cases hve1
        cases hstep with
        | env hout =>
          have hstarted : (lastState (M.init p_ends) h0).ref.started c = true := hout.1
          have hc0 : c = 0 := started_eq_zero_core hinv0.1 hstarted
          subst hc0
          have happend : beforeHw (h0 ++ [recvChoice (lastState (M.init p_ends) h0) 0
              { m with payload := d }]) =
              h0 ++ [recvChoice (lastState (M.init p_ends) h0) 0 { m with payload := d }] := by
            have hnb : ¬ Choice.byHardware
                (recvChoice (lastState (M.init p_ends) h0) 0 { m with payload := d }) := by
              simp only [recvChoice, Choice.byHardware, Bool.false_eq_true, not_false_eq_true]
            rw [beforeHw_append_of_none hnone hnb, hseg0]
          have hlast : lastState (M.init p_ends)
              (h0 ++ [recvChoice (lastState (M.init p_ends) h0) 0 { m with payload := d }]) =
              (recvChoice (lastState (M.init p_ends) h0) 0 { m with payload := d }).2 := by
            simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
              Option.map_some, Option.getD_some]
          rw [happend, hlast]
          rw [recvsBy_append]
          have hcount : (CEv.emit (some (.env (.recv 0 { m with payload := d })))).countP
              (fun st =>
                match st with
                | .recv c' m' => c' == 0 && m'.qid == 0
                | _ => false) = 1 := by
            simp only [CEv.emit, hmq, List.countP_cons, List.countP_nil, ↓reduceIte,
              decide_eq_true_eq]
            rfl
          show recvsBy 0 0 h0 + (CEv.emit (some (.env (.recv 0 { m with payload := d })))).countP (fun st =>
              match st with
              | .recv c' m' => c' == 0 && m'.qid == 0
              | _ => false) = _
          rw [hcount, ih]
          show ((lastState (M.init p_ends) h0).ref.received.filter
              (fun p : Ctx × Msg => p.2.qid == 0)).length + 1 =
            (((lastState (M.init p_ends) h0).ref.received ++
              [((0, { m with payload := d }) : Ctx × Msg)]).filter
              (fun p : Ctx × Msg => p.2.qid == 0)).length
          simp only [List.filter_append, List.length_append, List.filter_cons, hmq,
            show ((0 : Nat) == 0) = true from rfl, ↓reduceIte, List.filter_nil, List.length_cons, List.length_nil]

end Gabbro.Core.Goal.M1
