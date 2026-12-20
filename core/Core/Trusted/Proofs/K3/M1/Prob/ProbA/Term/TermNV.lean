module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Term.TermGuarantees
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Term.TermActChoice

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The acting adversary at `p_term` and the non-vacuity witnesses for its
  termination and expectation declarations (NV:360 and NV:365 over A): the
  adversary always makes the acting choice while the context is started and
  not ended, and waits otherwise.
-/

/-- The acting adversary at `p_term` under hardware `hw`. -/
noncomputable def termAdv (hw : Hw) (u0 : CSys) (h : List Choice) : Choice :=
  let u := lastState u0 h
  if u.ref.started 0 = true ∧ u.ref.ended 0 = false then
    actChoice (elaborateText p_term) hw u 0
  else (none, u)

/-- The acting adversary at a started, not ended state. -/
theorem termAdv_act {hw : Hw} {u0 : CSys} {h : List Choice}
    (hcond : (lastState u0 h).ref.started 0 = true ∧
      (lastState u0 h).ref.ended 0 = false) :
    termAdv hw u0 h = actChoice (elaborateText p_term) hw (lastState u0 h) 0 := by
  show (if (lastState u0 h).ref.started 0 = true ∧ (lastState u0 h).ref.ended 0 = false
    then actChoice (elaborateText p_term) hw (lastState u0 h) 0
    else (none, lastState u0 h)) =
    actChoice (elaborateText p_term) hw (lastState u0 h) 0
  rw [if_pos hcond]

/-- The acting adversary at a state that is not started and not ended. -/
theorem termAdv_wait {hw : Hw} {u0 : CSys} {h : List Choice}
    (hcond : ¬ ((lastState u0 h).ref.started 0 = true ∧
      (lastState u0 h).ref.ended 0 = false)) :
    termAdv hw u0 h = (none, lastState u0 h) := by
  show (if (lastState u0 h).ref.started 0 = true ∧ (lastState u0 h).ref.ended 0 = false
    then actChoice (elaborateText p_term) hw (lastState u0 h) 0
    else (none, lastState u0 h)) = (none, lastState u0 h)
  rw [if_neg hcond]

/-- At an invariant state the address holds an instruction. -/
theorem term_instr_exists_of_termInv {u : CSys} (hu : TermInv u) :
    ∃ i, (elaborateText p_term).instr (u.ctl 0).pc = some i := by
  obtain ⟨-, -, -, -, -, hphase⟩ := hu
  rcases hphase with ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ | ⟨hpc, -, -, -, -⟩ |
    ⟨hpc, -, -, -, -⟩
  · exact ⟨.ask 0, by rw [hpc, term_instr_elab]; rfl⟩
  · exact ⟨.const 3 0, by
      rw [hpc, term_instr_elab]
      simp only [show ¬(pTermD.length + 1 = pTermD.length) by omega, ↓reduceIte]⟩
  · exact ⟨.const 4 10, by
      rw [hpc, term_instr_elab]
      simp only [show ¬(pTermD.length + 2 = pTermD.length) by omega,
        show ¬(pTermD.length + 2 = pTermD.length + 1) by omega,
        ↓reduceIte]⟩
  · exact ⟨.const 5 1, by
      rw [hpc, term_instr_elab]
      simp only [show ¬(pTermD.length + 3 = pTermD.length) by omega,
        show ¬(pTermD.length + 3 = pTermD.length + 1) by omega,
        show ¬(pTermD.length + 3 = pTermD.length + 2) by omega, ↓reduceIte]⟩
  · exact ⟨.take 1 0, by
      rw [hpc, term_instr_elab]
      simp only [show ¬(pTermD.length + 4 = pTermD.length) by omega,
        show ¬(pTermD.length + 4 = pTermD.length + 1) by omega,
        show ¬(pTermD.length + 4 = pTermD.length + 2) by omega,
        show ¬(pTermD.length + 4 = pTermD.length + 3) by omega, ↓reduceIte]⟩
  · exact ⟨.msgPayload 2 1, by
      rw [hpc, term_instr_elab]
      simp only [show ¬(pTermD.length + 5 = pTermD.length) by omega,
        show ¬(pTermD.length + 5 = pTermD.length + 1) by omega,
        show ¬(pTermD.length + 5 = pTermD.length + 2) by omega, show ¬(pTermD.length + 5 = pTermD.length + 3) by omega,
        show ¬(pTermD.length + 5 = pTermD.length + 4) by omega, ↓reduceIte]⟩
  · exact ⟨.branch 2 (pTermD.length + 10), by
      rw [hpc, term_instr_elab]
      simp only [show ¬(pTermD.length + 6 = pTermD.length) by omega,
        show ¬(pTermD.length + 6 = pTermD.length + 1) by omega,
        show ¬(pTermD.length + 6 = pTermD.length + 2) by omega, show ¬(pTermD.length + 6 = pTermD.length + 3) by omega,
        show ¬(pTermD.length + 6 = pTermD.length + 4) by omega,
        show ¬(pTermD.length + 6 = pTermD.length + 5) by omega, ↓reduceIte]⟩
  · exact ⟨.arith .add 3 3 5, by
      rw [hpc, term_instr_elab]
      simp only [show ¬(pTermD.length + 7 = pTermD.length) by omega,
        show ¬(pTermD.length + 7 = pTermD.length + 1) by omega,
        show ¬(pTermD.length + 7 = pTermD.length + 2) by omega, show ¬(pTermD.length + 7 = pTermD.length + 3) by omega,
        show ¬(pTermD.length + 7 = pTermD.length + 4) by omega, show ¬(pTermD.length + 7 = pTermD.length + 5) by omega,
        show ¬(pTermD.length + 7 = pTermD.length + 6) by omega, ↓reduceIte]⟩
  · exact ⟨.arith .sub 6 4 3, by
      rw [hpc, term_instr_elab]
      simp only [show ¬(pTermD.length + 8 = pTermD.length) by omega,
        show ¬(pTermD.length + 8 = pTermD.length + 1) by omega,
        show ¬(pTermD.length + 8 = pTermD.length + 2) by omega, show ¬(pTermD.length + 8 = pTermD.length + 3) by omega,
        show ¬(pTermD.length + 8 = pTermD.length + 4) by omega, show ¬(pTermD.length + 8 = pTermD.length + 5) by omega,
        show ¬(pTermD.length + 8 = pTermD.length + 6) by omega,
        show ¬(pTermD.length + 8 = pTermD.length + 7) by omega, ↓reduceIte]⟩
  · exact ⟨.branch 6 (pTermD.length + 4), by
      rw [hpc, term_instr_elab]
      simp only [show ¬(pTermD.length + 9 = pTermD.length) by omega,
        show ¬(pTermD.length + 9 = pTermD.length + 1) by omega,
        show ¬(pTermD.length + 9 = pTermD.length + 2) by omega, show ¬(pTermD.length + 9 = pTermD.length + 3) by omega,
        show ¬(pTermD.length + 9 = pTermD.length + 4) by omega, show ¬(pTermD.length + 9 = pTermD.length + 5) by omega,
        show ¬(pTermD.length + 9 = pTermD.length + 6) by omega, show ¬(pTermD.length + 9 = pTermD.length + 7) by omega,
        show ¬(pTermD.length + 9 = pTermD.length + 8) by omega, ↓reduceIte]⟩
  · exact ⟨.stop, by
      rw [hpc, term_instr_elab]
      simp only [show ¬(pTermD.length + 10 = pTermD.length) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 1) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 2) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 3) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 4) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 5) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 6) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 7) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 8) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 9) by omega, ↓reduceIte]⟩
  · exact ⟨.stop, by
      rw [hpc, term_instr_elab]
      simp only [show ¬(pTermD.length + 10 = pTermD.length) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 1) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 2) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 3) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 4) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 5) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 6) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 7) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 8) by omega,
        show ¬(pTermD.length + 10 = pTermD.length + 9) by omega, ↓reduceIte]⟩

/-- The acting adversary makes no draw. -/
theorem termAdv_randomDraw_none {hw : Hw} {u0 : CSys} {h : List Choice} :
    randomDraw (Decl.ofText p_term) (termAdv hw u0 h).1 = none := by
  by_cases hcond : (lastState u0 h).ref.started 0 = true ∧
      (lastState u0 h).ref.ended 0 = false
  · have hAdv := termAdv_act (hw := hw) hcond
    rw [hAdv]
    by_cases hi : ∃ i, (elaborateText p_term).instr ((lastState u0 h).ctl 0).pc = some i
    · obtain ⟨i, hi⟩ := hi
      simp only [actChoice, hi, randomDraw]
    · have hi2 : (elaborateText p_term).instr ((lastState u0 h).ctl 0).pc = none := by
        cases h3 : (elaborateText p_term).instr ((lastState u0 h).ctl 0).pc with
        | none => rfl
        | some i => exact absurd ⟨i, h3⟩ hi
      simp only [actChoice, hi2, randomDraw]
  · have hAdv := termAdv_wait (hw := hw) hcond
    rw [hAdv]
    rfl

/-- The drawn choice of the acting adversary at an invariant, started and
    not ended state is its acting choice. -/
theorem termAdv_withDraw_act {hw : Hw} {u0 : CSys} {h : List Choice} {d : Nat}
    (hcond : (lastState u0 h).ref.started 0 = true ∧
      (lastState u0 h).ref.ended 0 = false) :
    withDraw (Decl.ofText p_term) (lastState u0 h) (termAdv hw u0 h) d =
      actChoice (elaborateText p_term) hw (lastState u0 h) 0 := by
  have hAdv := termAdv_act (hw := hw) hcond
  have hnone := termAdv_randomDraw_none (hw := hw) (u0 := u0) (h := h)
  have hwd0 : withDraw (Decl.ofText p_term) (lastState u0 h) (termAdv hw u0 h) d =
      termAdv hw u0 h := by
    simp only [withDraw, hnone]
  rw [hwd0, hAdv]

/-- Every state reached under the acting adversary at `p_term` keeps the
    invariant. -/
theorem termInv_of_reached_termAdv {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false) {h : List Choice}
    (hr : Reached (M.decl p_term) (M.init p_term) (termAdv hw (M.init p_term)) h) :
    TermInv (lastState (M.init p_term) h) := by
  induction hr with
  | nil =>
    simp only [lastState, List.getLast?_nil, Option.map_none, Option.getD_none]
    exact termInv_init hE
  | @step h0 d hd hr ih =>
    cases hrnd : randomDraw (M.decl p_term) (termAdv hw (M.init p_term) h0).1 with
    | none =>
      simp only [CodeModel.decl, hrnd, Option.map_none]
      have hlast : lastState (M.init p_term) (h0 ++ [termAdv hw (M.init p_term) h0]) =
          (termAdv hw (M.init p_term) h0).2 := by
        simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.map_some, Option.getD_some]
      by_cases hcond : (lastState (M.init p_term) h0).ref.started 0 = true ∧
          (lastState (M.init p_term) h0).ref.ended 0 = false
      · rw [hlast, termAdv_act hcond]
        exact (term_actChoice_step hf hc ih hcond.2).2
      · rw [hlast, termAdv_wait hcond]
        exact ih
    | some x =>
      have hnone : randomDraw (M.decl p_term) (termAdv hw (M.init p_term) h0).1 = none :=
        termAdv_randomDraw_none
      rw [hnone] at hrnd
      cases hrnd

/-- The acting adversary at `p_term` is valid. -/
theorem termAdv_valid {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false) :
    Adversary.Valid (M.code p_term) (M.decl p_term) hw (M.init p_term)
      (termAdv hw (M.init p_term)) := by
  intro h d hr hd
  rw [term_code_eq hE]
  have hinv := termInv_of_reached_termAdv hE hf hc hr
  by_cases hcond : (lastState (M.init p_term) h).ref.started 0 = true ∧
      (lastState (M.init p_term) h).ref.ended 0 = false
  · have hwd : withDraw (M.decl p_term) (lastState (M.init p_term) h)
        (termAdv hw (M.init p_term) h) d =
        actChoice (elaborateText p_term) hw (lastState (M.init p_term) h) 0 :=
      termAdv_withDraw_act hcond
    refine Or.inl ?_
    rw [hwd]
    exact (term_actChoice_step hf hc hinv hcond.2).1
  · have hAdv := termAdv_wait (hw := hw) hcond
    have hwd : withDraw (M.decl p_term) (lastState (M.init p_term) h)
        (termAdv hw (M.init p_term) h) d =
        (none, lastState (M.init p_term) h) := by
      simp only [withDraw, hAdv]
      rfl
    refine Or.inr ⟨?_, ?_⟩ <;> rw [hwd]

/-- The acting adversary at `p_term` draws no random answer, so it answers
    every ask at most once. -/
theorem termAdv_once {M : CodeModel} {hw : Hw} :
    Adversary.OncePerAsk (M.decl p_term) (M.init p_term) (termAdv hw (M.init p_term)) := by
  intro h c m ws hr hrnd
  have hnone := termAdv_randomDraw_none (hw := hw) (u0 := M.init p_term) (h := h)
  have hrnd2 : randomDraw (Decl.ofText p_term) (termAdv hw (M.init p_term) h).1 =
      some (c, m, ws) := hrnd
  rw [hnone] at hrnd2
  cases hrnd2

/-- The first acting choice of the acting adversary at `p_term`, its reached
    one-step history, and the acting count and expectation of that history. -/
theorem termAdv_first {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw} :
    termAdv hw (M.init p_term) [] =
        actChoice (elaborateText p_term) hw (M.init p_term) 0 ∧
    Reached (M.decl p_term) (M.init p_term) (termAdv hw (M.init p_term))
      [termAdv hw (M.init p_term) []] ∧
    actsCount 0 (beforeHw [termAdv hw (M.init p_term) []]) = 1 := by
  have hinv0 := termInv_init hE
  have hstarted : (M.init p_term).ref.started 0 = true := term_started0 hinv0
  have hpc0 : ((M.init p_term).ctl 0).pc = pTermD.length := by
    have h1 : (M.init p_term).ctl 0 = Ctl.init (elaborateText p_term) 0 := by
      simp only [CodeModel.init, term_code_eq hE, codeInit]
    rw [h1]
    show (Ctl.init (elaborateText p_term) 0).pc = pTermD.length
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
  have hlast0 : lastState (M.init p_term) ([] : List Choice) = M.init p_term := by
    simp only [lastState, List.getLast?_nil, Option.map_none, Option.getD_none]
  have hAdv0 : termAdv hw (M.init p_term) [] =
      actChoice (elaborateText p_term) hw (M.init p_term) 0 := by
    simp only [termAdv, hlast0]
    rw [if_pos ⟨hstarted, hend0⟩]
  have hi : (elaborateText p_term).instr ((M.init p_term).ctl 0).pc = some (.ask 0) := by
    rw [hpc0, term_instr_elab]
    rfl
  obtain ⟨vv, d, cell, w, rd, hev⟩ := actChoice_ask_event (hw := hw) hi
  have hseg1 : beforeHw [actChoice (elaborateText p_term) hw (M.init p_term) 0] =
      [actChoice (elaborateText p_term) hw (M.init p_term) 0] := by
    apply beforeHw_eq_of_none
    intro ch hmem
    simp only [List.mem_singleton] at hmem
    subst hmem
    simp only [Choice.byHardware, hev, Bool.false_eq_true, not_false_eq_true]
  have hacts : actsCount 0 [actChoice (elaborateText p_term) hw (M.init p_term) 0] = 1 := by
    obtain ⟨r', vv', d', cell', w', rd', hch1⟩ := actChoice_event_some (hw := hw) hi
    rw [show ([actChoice (elaborateText p_term) hw (M.init p_term) 0] : List Choice) =
      ([] ++ [actChoice (elaborateText p_term) hw (M.init p_term) 0]) from rfl,
      actsCount_append, hch1]
    rfl
  have hreach : Reached (M.decl p_term) (M.init p_term) (termAdv hw (M.init p_term))
      [termAdv hw (M.init p_term) []] := by
    have hd0 : Drawable ((randomDraw (M.decl p_term) (termAdv hw (M.init p_term) []).1).map
        (fun r => r.2.2)) 0 := by
      intro ws hw'
      have hnone := termAdv_randomDraw_none (hw := hw) (u0 := M.init p_term)
        (h := ([] : List Choice))
      have hrnd2 : randomDraw (Decl.ofText p_term) (termAdv hw (M.init p_term) []).1 =
          (randomDraw (M.decl p_term) (termAdv hw (M.init p_term) []).1) := rfl
      rw [← hrnd2, hnone] at hw'
      simp only [Option.map_none] at hw'
      cases hw'
    have hr0 : Reached (M.decl p_term) (M.init p_term) (termAdv hw (M.init p_term)) [] :=
      ReachedG.nil
    have hst := ReachedG.step 0 hd0 hr0
    have hrnd : ((randomDraw (M.decl p_term) (termAdv hw (M.init p_term) []).1).map
        (fun r => r.2.2)) = none := by
      have hnone := termAdv_randomDraw_none (hw := hw) (u0 := M.init p_term)
        (h := ([] : List Choice))
      have hrnd2 : randomDraw (Decl.ofText p_term) (termAdv hw (M.init p_term) []).1 =
          (randomDraw (M.decl p_term) (termAdv hw (M.init p_term) []).1) := rfl
      simp only [← hrnd2, hnone, Option.map_none]
    simp only [List.nil_append, hrnd] at hst
    exact hst
  refine ⟨hAdv0, hreach, ?_⟩
  rw [hAdv0, hseg1]
  exact hacts

/-- NV:360 for `p_term` over A. -/
theorem k3m1_nv360 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_term) {hw : Hw} (hrows : M.rowsHold p_term hw) :
    ∃ p h c, ∃ A : Adversary, M.accepts p ∧ M.rowsHold p h ∧
      (M.decl p).terminates c = true ∧
      A.Valid (M.code p) (M.decl p) h (M.init p) ∧
      A.OncePerAsk (M.decl p) (M.init p) ∧
      ∃ hs, Reached (M.decl p) (M.init p) A hs ∧ 0 < actsCount c (beforeHw hs) ∧
      (∀ ε : ℚ, 0 < ε → ∃ n, ∀ k, probOf (M.decl p) (M.init p) A
        (fun hh => StepsWithoutEnd (M.code p) (M.decl p) h (M.init p) c n (beforeHw hh))
        k ≤ ε) := by
  obtain ⟨hf, hc⟩ := term_rowsHold_faultfree hE hrows
  have hG := k3m1_term_probGuarantees hE hrows 0
  have hfirst := termAdv_first hE (hw := hw)
  refine ⟨p_term, hw, 0, termAdv hw (M.init p_term), hacc, hrows, pTerm_decl.1,
    termAdv_valid hE hf hc, termAdv_once, [termAdv hw (M.init p_term) []], hfirst.2.1, ?_,
    fun ε hε => (hG.2 _ (termAdv_valid hE hf hc) (fun _ => termAdv_once)).2.1 0 pTerm_decl.1 ε hε⟩
  have h1 := hfirst.2.2
  omega

/-- NV:365 for `p_term` over A. -/
theorem k3m1_nv365 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts p_term) {hw : Hw} (hrows : M.rowsHold p_term hw) :
    ∃ p h c b, ∃ A : Adversary, M.accepts p ∧ M.rowsHold p h ∧
      (M.decl p).expected c = some b ∧
      A.Valid (M.code p) (M.decl p) h (M.init p) ∧
      A.OncePerAsk (M.decl p) (M.init p) ∧
      ∃ hs, Reached (M.decl p) (M.init p) A hs ∧ 0 < actsCount c (beforeHw hs) ∧
      ∃ k, 0 < expOf (M.decl p) (M.init p) A
          (fun hh => (actsCount c (beforeHw hh) : ℚ)) k [] ∧
        expOf (M.decl p) (M.init p) A (fun hh => (actsCount c (beforeHw hh) : ℚ)) k [] ≤
          b := by
  obtain ⟨hf, hc⟩ := term_rowsHold_faultfree hE hrows
  have hG := k3m1_term_probGuarantees hE hrows 0
  have hfirst := termAdv_first hE (hw := hw)
  have hexp : expOf (M.decl p_term) (M.init p_term) (termAdv hw (M.init p_term))
      (fun hh => (actsCount 0 (beforeHw hh) : ℚ)) 1 [] = 1 := by
    have hrnd : ((randomDraw (M.decl p_term) (termAdv hw (M.init p_term) []).1).map
        (fun r => r.2.2)) = none := by
      have hnone := termAdv_randomDraw_none (hw := hw) (u0 := M.init p_term)
        (h := ([] : List Choice))
      have hrnd2 : randomDraw (Decl.ofText p_term) (termAdv hw (M.init p_term) []).1 =
          (randomDraw (M.decl p_term) (termAdv hw (M.init p_term) []).1) := rfl
      simp only [← hrnd2, hnone, Option.map_none]
    simp only [expOf, expOfG, hrnd, List.nil_append, hfirst.2.2, Nat.cast_one]
  refine ⟨p_term, hw, 0, 1000, termAdv hw (M.init p_term), hacc, hrows, pTerm_decl.2.1,
    termAdv_valid hE hf hc, termAdv_once, [termAdv hw (M.init p_term) []], hfirst.2.1, ?_,
    1, ?_, ?_⟩
  · have h1 := hfirst.2.2
    omega
  · rw [hexp]
    norm_num
  · exact (hG.2 _ (termAdv_valid hE hf hc) (fun _ => termAdv_once)).2.2.1 0 1000 pTerm_decl.2.1 1

end Gabbro.Core.Goal.M1
