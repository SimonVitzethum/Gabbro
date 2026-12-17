module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.CoreInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Code and declaration facts of `p_ends`, and its reachable-state invariant:
  context `0` walks its eight addresses, register `0` and `1` staying `0`,
  register `2` holding the payload of the taken answer after the message
  payload instruction, and the message register holding an answer that
  arrived (or none). The long loop is reached exactly through the branch with
  a nonzero register `2`.
-/

/-- The code of `p_ends` under any model with the trusted elaboration: it
    declares no device, so the code is its elaboration. -/
theorem ends_code_eq {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.code p_ends = elaborateText p_ends := by
  have hdev : devicesOfText p_ends = [] := by
    simp only [devicesOfText, pEnds_text.1, pEndsD]
    rfl
  simp only [CodeModel.code, hE, hdev, Gabbro.Core.LibAB.withDevices]

/-- The instruction at each address of `p_ends`. -/
theorem ends_instr_elab : ∀ pc, (elaborateText p_ends).instr pc =
    if pc = 6 then some (.ask 0)
    else if pc = 7 then some (.take 1 0)
    else if pc = 8 then some (.msgPayload 2 1)
    else if pc = 9 then some (.branch 2 11)
    else if pc = 10 then some .stop
    else if pc = 11 then some (.take 1 0)
    else if pc = 12 then some (.send 0 0 0 0 false none)
    else if pc = 13 then some (.jump 11)
    else none := by
  intro pc
  by_cases h2 : pc = 6
  · subst h2
    have hs : pEndsS[0]? = some (.ask (.num 0)) := by
      simp only [pEndsS, List.getElem?_cons_zero]
    have h := pEnds_code 0 _ hs
    simp only [↓reduceIte]
    exact h
  · by_cases h3 : pc = 7
    · subst h3
      have hs : pEndsS[1]? = some (.take (.num 1) (.num 0)) := by
        simp only [pEndsS, List.getElem?_cons_succ, List.getElem?_cons_zero]
      have h := pEnds_code 1 _ hs
      have hlen : pEndsD.length + 1 = 7 := rfl
      rw [hlen] at h
      simp only [h2, ↓reduceIte]
      exact h
    · by_cases h4 : pc = 8
      · subst h4
        have hs : pEndsS[2]? = some (.msgPayload (.num 2) (.num 1)) := by
          simp only [pEndsS, List.getElem?_cons_succ, List.getElem?_cons_zero]
        have h := pEnds_code 2 _ hs
        have hlen : pEndsD.length + 2 = 8 := rfl
        rw [hlen] at h
        simp only [h2, h3, ↓reduceIte]
        exact h
      · by_cases h5 : pc = 9
        · subst h5
          have hs : pEndsS[3]? = some (.branch (.num 2) 11) := by
            simp only [pEndsS, List.getElem?_cons_succ, List.getElem?_cons_zero]
          have h := pEnds_code 3 _ hs
          have hlen : pEndsD.length + 3 = 9 := rfl
          rw [hlen] at h
          simp only [h2, h3, h4, ↓reduceIte]
          exact h
        · by_cases h6 : pc = 10
          · subst h6
            have hs : pEndsS[4]? = some .stop := by
              simp only [pEndsS, List.getElem?_cons_succ, List.getElem?_cons_zero]
            have h := pEnds_code 4 _ hs
            have hlen : pEndsD.length + 4 = 10 := rfl
            rw [hlen] at h
            simp only [h2, h3, h4, h5, ↓reduceIte]
            exact h
          · by_cases h7 : pc = 11
            · subst h7
              have hs : pEndsS[5]? = some (.take (.num 1) (.num 0)) := by
                simp only [pEndsS, List.getElem?_cons_succ, List.getElem?_cons_zero]
              have h := pEnds_code 5 _ hs
              have hlen : pEndsD.length + 5 = 11 := rfl
              rw [hlen] at h
              simp only [h2, h3, h4, h5, h6, ↓reduceIte]
              exact h
            · by_cases h8 : pc = 12
              · subst h8
                have hs : pEndsS[6]? = some (.send (.num 0) (.num 0) 0 0 false none) := by
                  simp only [pEndsS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                have h := pEnds_code 6 _ hs
                have hlen : pEndsD.length + 6 = 12 := rfl
                rw [hlen] at h
                simp only [h2, h3, h4, h5, h6, h7, ↓reduceIte]
                exact h
              · by_cases h9 : pc = 13
                · subst h9
                  have hs : pEndsS[7]? = some (.jump 11) := by
                    simp only [pEndsS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                  have h := pEnds_code 7 _ hs
                  have hlen : pEndsD.length + 7 = 13 := rfl
                  rw [hlen] at h
                  simp only [h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]
                  exact h
                · simp only [h2, h3, h4, h5, h6, h7, h8, h9, ↓reduceIte]
                  by_cases hlt : pc < 6
                  · have hdlen : pEndsD.length = 6 := rfl
                    have h := elaborateText_printTextOf_instr_header (ds := pEndsD)
                      (ss := pEndsS) pEnds_textOk pEnds_ne (j := pc) (by
                        rw [hdlen]; exact hlt)
                    exact h
                  · have hge : 14 ≤ pc := by omega
                    have hlen : (placed p_ends).length = 14 := by
                      show (placed (printTextOf pEndsD pEndsS)).length = 14
                      rw [placed_printTextOf pEnds_textOk pEnds_ne]
                      simp only [List.length_map, List.length_range, pEndsD, pEndsS,
                        List.length_cons, List.length_nil]
                    have hnone : (placed p_ends)[pc]? = none :=
                      List.getElem?_eq_none_iff.mpr (by rw [hlen]; omega)
                    show ((placed p_ends)[pc]?).bind Prod.fst = none
                    rw [hnone]
                    rfl

/-- Every context enters `p_ends` at its first body address `6`. -/
theorem ends_entry_elab : ∀ c, (elaborateText p_ends).entry c = 6 := by
  intro c
  have h := entry_printTextOf_default pEnds_declPrintable pEnds_textOk pEnds_ne c (by rfl)
  have hdlen : pEndsD.length = 6 := rfl
  rw [hdlen] at h
  exact h

/-- No context is outside in `p_ends`. -/
theorem ends_decl_outside : ∀ c, (Decl.ofText p_ends).outside c = false := by
  intro c
  simp only [p_ends, decl_outside_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
  simp only [pEndsD]
  rfl

/-- Every answer to `p_ends` carries label `0`. -/
theorem ends_decl_qlabel : ∀ q, (Decl.ofText p_ends).qlabel q = 0 := by
  intro q
  simp only [p_ends, decl_qlabel_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
  simp only [pEndsD]
  rfl

/-- The message register of `p_ends` holds nothing or an answer to question `0`
    that arrived. -/
def MsgFrozen (u : CSys) : Prop :=
  (u.ctl 0).msg 1 = none ∨
    ∃ m, (u.ctl 0).msg 1 = some m ∧ (0, m) ∈ u.ref.received ∧ m.qid = 0

/-- The reachable-state invariant of `p_ends`: the core, every other context at
    its entry control, registers `0` and `1` zero, and one of nine phases by
    address. -/
def InvEnds (u : CSys) : Prop :=
  RefCore u.ref ∧ (∀ c, c ≠ 0 → u.ctl c = Ctl.init (elaborateText p_ends) c) ∧
  (∀ c, c ≠ 0 → u.ref.ended c = false) ∧ (u.ctl 0).reg 0 = 0 ∧ (u.ctl 0).reg 1 = 0 ∧
  (((u.ctl 0).pc = 6 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).msg 1 = none ∧
        u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 7 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).msg 1 = none ∧
        u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 8 ∧ (u.ctl 0).reg 2 = 0 ∧ MsgFrozen u ∧
        u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 9 ∧ (u.ctl 0).reg 2 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧
        MsgFrozen u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 10 ∧ (u.ctl 0).reg 2 = 0 ∧
        ((u.ctl 0).msg 1 = none ∨ ∃ m, (u.ctl 0).msg 1 = some m ∧ m.payload = 0) ∧
        u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 11 ∧ (u.ctl 0).reg 2 ≠ 0 ∧ MsgFrozen u ∧
        u.ref.ended 0 = false ∧
        (∃ m, (0, m) ∈ u.ref.received ∧ m.qid = 0 ∧ m.payload = (u.ctl 0).reg 2)) ∨
    ((u.ctl 0).pc = 12 ∧ (u.ctl 0).reg 2 ≠ 0 ∧ MsgFrozen u ∧
        u.ref.ended 0 = false ∧
        (∃ m, (0, m) ∈ u.ref.received ∧ m.qid = 0 ∧ m.payload = (u.ctl 0).reg 2)) ∨
    ((u.ctl 0).pc = 13 ∧ (u.ctl 0).reg 2 ≠ 0 ∧ MsgFrozen u ∧
        u.ref.ended 0 = false ∧
        (∃ m, (0, m) ∈ u.ref.received ∧ m.qid = 0 ∧ m.payload = (u.ctl 0).reg 2)) ∨
    ((u.ctl 0).pc = 10 ∧ (u.ctl 0).reg 2 = 0 ∧
        ((u.ctl 0).msg 1 = none ∨ ∃ m, (u.ctl 0).msg 1 = some m ∧ m.payload = 0) ∧
        u.ref.ended 0 = true ∧ True))

/-- The start state of `p_ends` keeps the invariant, at the ask. -/
theorem invEnds_init {M : CodeModel} (hE : M.elaborate = elaborateText) :
    InvEnds (M.init p_ends) := by
  have hinit : M.init p_ends =
      codeInit (elaborateText p_ends) (fun _ => 0) none := by
    simp only [CodeModel.init, CodeModel.initDom, ends_code_eq hE, pEnds_text.2.2.2.2]
    have hdom : domainsOfText p_ends = fun _ => 0 := by
      funext c
      simp only [p_ends, domainsOfText_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
      simp only [pEndsD]
      rfl
    rw [hdom]
  rw [hinit]
  refine ⟨refCore_init, fun c _ => rfl, fun c _ => rfl, rfl, rfl, Or.inl ⟨?_, rfl, rfl, rfl,
    True.intro⟩⟩
  show (Ctl.init (elaborateText p_ends) 0).pc = 6
  simp only [Ctl.init, ends_entry_elab]

/-- An answer to another question does not change the newest answer to `q`. -/
theorem newestReceived_recv_ne {s : State} {c : Ctx} {m : Msg} {q : Nat}
    (h : m.qid ≠ q) :
    newestReceived (Step.apply s (.recv c m)) c q = newestReceived s c q := by
  simp only [newestReceived]
  change (((s.received ++ [(c, m)]).filter
    (fun p => decide (p.1 = c ∧ p.2.qid = q))).getLast?).map Prod.snd =
    ((s.received.filter (fun p => decide (p.1 = c ∧ p.2.qid = q))).getLast?).map Prod.snd
  rw [List.filter_append]
  have hf1 : ([(c, m)]).filter (fun p => decide (p.1 = c ∧ p.2.qid = q)) = [] := by
    rw [List.filter_cons_of_neg]
    · rfl
    · simp only [decide_eq_true_eq]
      intro hcon
      exact h hcon.2
  rw [hf1, List.append_nil]

/-- The acting choice is a step of machine A, as a step (not only a wait). -/
theorem actChoice_cstep' {code : Code} {decl : Decl} {hw : Hw} {u : CSys} {c : Ctx}
    {i : Instr} (hfin : ¬ CodeFinal decl u) (hout : decl.outside c = false)
    (hst : u.ref.started c = true) (hend : u.ref.ended c = false)
    (hi : code.instr (u.ctl c).pc = some i)
    (hexec : Exec hw u.ref c ((u.ctl c).atJoin code) (actDur hw u c i) u.wallTimeline i
      (execStepOf c u.ref ((u.ctl c).atJoin code) i)
      (execCtlOf u.ref ((u.ctl c).atJoin code) i)) :
    CStep code decl hw u (actChoice code hw u c).1 (actChoice code hw u c).2 := by
  simp only [actChoice, hi]
  exact CStep.act hfin hout hst hend hi hexec

end Gabbro.Core.Goal.M1
