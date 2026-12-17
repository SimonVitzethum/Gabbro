module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.CoreInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Code and declaration facts of `p_term`, and its reachable-state invariant:
  context `0` walks its eight addresses, register `0` and `1` staying `0`,
  register `2` holding the payload of the taken answer after the message
  payload instruction, and the message register holding an answer that
  arrived (or none). The long loop is reached exactly through the branch with
  a nonzero register `2`.
-/

/-- The code of `p_term` under any model with the trusted elaboration: it
    declares no device, so the code is its elaboration. -/
theorem term_code_eq {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.code p_term = elaborateText p_term := by
  have hdev : devicesOfText p_term = [] := by
    simp only [devicesOfText, pTerm_text.1, pTermD]
    rfl
  simp only [CodeModel.code, hE, hdev, Gabbro.Core.LibAB.withDevices]

/-- The instruction at each address of `p_term`. -/
theorem term_instr_elab : ∀ pc, (elaborateText p_term).instr pc =
    if pc = 7 then some (.ask 0)
    else if pc = 8 then some (.const 3 0)
    else if pc = 9 then some (.const 4 10)
    else if pc = 10 then some (.const 5 1)
    else if pc = 11 then some (.take 1 0)
    else if pc = 12 then some (.msgPayload 2 1)
    else if pc = 13 then some (.branch 2 17)
    else if pc = 14 then some (.arith .add 3 3 5)
    else if pc = 15 then some (.arith .sub 6 4 3)
    else if pc = 16 then some (.branch 6 11)
    else if pc = 17 then some (.stop)
    else none := by
  intro pc
  by_cases h3 : pc = 7
  · subst h3
    have hs : pTermS[0]? = some (.ask (.num 0)) := by
      simp only [pTermS, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have h := pTerm_code 0 _ hs
    have hlen : pTermD.length + 0 = 7 := rfl
    rw [hlen] at h
    simp only [↓reduceIte]
    exact h
  · by_cases h4 : pc = 8
    · subst h4
      have hs : pTermS[1]? = some (.const (.num 3) 0) := by
        simp only [pTermS, List.getElem?_cons_succ, List.getElem?_cons_zero]
      have h := pTerm_code 1 _ hs
      have hlen : pTermD.length + 1 = 8 := rfl
      rw [hlen] at h
      simp only [h3, ↓reduceIte]
      exact h
    · by_cases h5 : pc = 9
      · subst h5
        have hs : pTermS[2]? = some (.const (.num 4) 10) := by
          simp only [pTermS, List.getElem?_cons_succ, List.getElem?_cons_zero]
        have h := pTerm_code 2 _ hs
        have hlen : pTermD.length + 2 = 9 := rfl
        rw [hlen] at h
        simp only [h3, h4, ↓reduceIte]
        exact h
      · by_cases h6 : pc = 10
        · subst h6
          have hs : pTermS[3]? = some (.const (.num 5) 1) := by
            simp only [pTermS, List.getElem?_cons_succ, List.getElem?_cons_zero]
          have h := pTerm_code 3 _ hs
          have hlen : pTermD.length + 3 = 10 := rfl
          rw [hlen] at h
          simp only [h3, h4, h5, ↓reduceIte]
          exact h
        · by_cases h7 : pc = 11
          · subst h7
            have hs : pTermS[4]? = some (.take (.num 1) (.num 0)) := by
              simp only [pTermS, List.getElem?_cons_succ, List.getElem?_cons_zero]
            have h := pTerm_code 4 _ hs
            have hlen : pTermD.length + 4 = 11 := rfl
            rw [hlen] at h
            simp only [h3, h4, h5, h6, ↓reduceIte]
            exact h
          · by_cases h8 : pc = 12
            · subst h8
              have hs : pTermS[5]? = some (.msgPayload (.num 2) (.num 1)) := by
                simp only [pTermS, List.getElem?_cons_succ, List.getElem?_cons_zero]
              have h := pTerm_code 5 _ hs
              have hlen : pTermD.length + 5 = 12 := rfl
              rw [hlen] at h
              simp only [h3, h4, h5, h6, h7, ↓reduceIte]
              exact h
            · by_cases h9 : pc = 13
              · subst h9
                have hs : pTermS[6]? = some (.branch (.num 2) 17) := by
                  simp only [pTermS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                have h := pTerm_code 6 _ hs
                have hlen : pTermD.length + 6 = 13 := rfl
                rw [hlen] at h
                simp only [h3, h4, h5, h6, h7, h8, ↓reduceIte]
                exact h
              · by_cases h10 : pc = 14
                · subst h10
                  have hs : pTermS[7]? = some (.arith .add (.num 3) (.num 3) (.num 5)) := by
                    simp only [pTermS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                  have h := pTerm_code 7 _ hs
                  have hlen : pTermD.length + 7 = 14 := rfl
                  rw [hlen] at h
                  simp only [h3, h4, h5, h6, h7, h8, h9, ↓reduceIte]
                  exact h
                · by_cases h11 : pc = 15
                  · subst h11
                    have hs : pTermS[8]? = some (.arith .sub (.num 6) (.num 4) (.num 3)) := by
                      simp only [pTermS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                    have h := pTerm_code 8 _ hs
                    have hlen : pTermD.length + 8 = 15 := rfl
                    rw [hlen] at h
                    simp only [h3, h4, h5, h6, h7, h8, h9, h10, ↓reduceIte]
                    exact h
                  · by_cases h12 : pc = 16
                    · subst h12
                      have hs : pTermS[9]? = some (.branch (.num 6) 11) := by
                        simp only [pTermS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                      have h := pTerm_code 9 _ hs
                      have hlen : pTermD.length + 9 = 16 := rfl
                      rw [hlen] at h
                      simp only [h3, h4, h5, h6, h7, h8, h9, h10, h11, ↓reduceIte]
                      exact h
                    · by_cases h13 : pc = 17
                      · subst h13
                        have hs : pTermS[10]? = some (.stop) := by
                          simp only [pTermS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                        have h := pTerm_code 10 _ hs
                        have hlen : pTermD.length + 10 = 17 := rfl
                        rw [hlen] at h
                        simp only [h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ↓reduceIte]
                        exact h
                      · simp only [h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, ↓reduceIte]
                        by_cases hlt : pc < 7
                        · have hdlen : pTermD.length = 7 := rfl
                          have h := elaborateText_printTextOf_instr_header (ds := pTermD)
                            (ss := pTermS) pTerm_textOk pTerm_ne (j := pc) (by
                              rw [hdlen]; exact hlt)
                          exact h
                        · have hge : 18 ≤ pc := by omega
                          have hlen : (placed p_term).length = 18 := by
                            show (placed (printTextOf pTermD pTermS)).length = 18
                            rw [placed_printTextOf pTerm_textOk pTerm_ne]
                            simp only [List.length_map, List.length_range, pTermD, pTermS,
                              List.length_cons, List.length_nil]
                          have hnone : (placed p_term)[pc]? = none :=
                            List.getElem?_eq_none_iff.mpr (by rw [hlen]; omega)
                          show ((placed p_term)[pc]?).bind Prod.fst = none
                          rw [hnone]
                          rfl
theorem term_entry_elab : ∀ c, (elaborateText p_term).entry c = 7 := by
  intro c
  have h := entry_printTextOf_default pTerm_declPrintable pTerm_textOk pTerm_ne c (by rfl)
  have hdlen : pTermD.length = 7 := rfl
  rw [hdlen] at h
  exact h

/-- No context is outside in `p_term`. -/
theorem term_decl_outside : ∀ c, (Decl.ofText p_term).outside c = false := by
  intro c
  simp only [p_term, decl_outside_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne]
  simp only [pTermD]
  rfl

/-- Every answer to `p_term` carries label `0`. -/
theorem term_decl_qlabel : ∀ q, (Decl.ofText p_term).qlabel q = 0 := by
  intro q
  simp only [p_term, decl_qlabel_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne]
  simp only [pTermD]
  rfl

/-- The message register of `p_term` holds nothing or an answer to question `0`
    that arrived. -/
def TermMsgFrozen (u : CSys) : Prop :=
  (u.ctl 0).msg 1 = none ∨
    ∃ m, (u.ctl 0).msg 1 = some m ∧ (0, m) ∈ u.ref.received ∧ m.qid = 0

/-- The reachable-state invariant of `p_term`: the core, every other context at
    its entry control, registers `0` and `1` zero, and one of nine phases by
    address. -/
def TermInv (u : CSys) : Prop :=
  RefCore u.ref ∧ (∀ c, c ≠ 0 → u.ctl c = Ctl.init (elaborateText p_term) c) ∧
  (∀ c, c ≠ 0 → u.ref.ended c = false) ∧ (u.ctl 0).reg 0 = 0 ∧ (u.ctl 0).reg 1 = 0 ∧
  (((u.ctl 0).pc = 7 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).msg 1 = none ∧
        u.ref.ended 0 = false ∧
        ((u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧ (u.ctl 0).reg 5 = 0 ∧
          (u.ctl 0).reg 6 = 0)) ∨
    ((u.ctl 0).pc = 8 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).msg 1 = none ∧
        u.ref.ended 0 = false ∧
        ((u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧ (u.ctl 0).reg 5 = 0 ∧
          (u.ctl 0).reg 6 = 0)) ∨
    ((u.ctl 0).pc = 9 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).msg 1 = none ∧
        u.ref.ended 0 = false ∧
        ((u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 0 ∧ (u.ctl 0).reg 5 = 0 ∧
          (u.ctl 0).reg 6 = 0)) ∨
    ((u.ctl 0).pc = 10 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).msg 1 = none ∧
        u.ref.ended 0 = false ∧
        ((u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 4 = 10 ∧ (u.ctl 0).reg 5 = 0 ∧
          (u.ctl 0).reg 6 = 0)) ∨
    ((u.ctl 0).pc = 11 ∧ (u.ctl 0).reg 2 = 0 ∧ TermMsgFrozen u ∧
        u.ref.ended 0 = false ∧
        ((u.ctl 0).reg 3 ≤ 9 ∧ (u.ctl 0).reg 4 = 10 ∧ (u.ctl 0).reg 5 = 1 ∧ True)) ∨
    ((u.ctl 0).pc = 12 ∧ (u.ctl 0).reg 2 = 0 ∧ TermMsgFrozen u ∧
        u.ref.ended 0 = false ∧
        ((u.ctl 0).reg 3 ≤ 9 ∧ (u.ctl 0).reg 4 = 10 ∧ (u.ctl 0).reg 5 = 1 ∧ True)) ∨
    ((u.ctl 0).pc = 13 ∧ (u.ctl 0).reg 2 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧
        TermMsgFrozen u ∧ u.ref.ended 0 = false ∧
        ((u.ctl 0).reg 3 ≤ 9 ∧ (u.ctl 0).reg 4 = 10 ∧ (u.ctl 0).reg 5 = 1 ∧ True)) ∨
    ((u.ctl 0).pc = 14 ∧ (u.ctl 0).reg 2 = 0 ∧ TermMsgFrozen u ∧
        u.ref.ended 0 = false ∧
        ((u.ctl 0).reg 3 ≤ 9 ∧ (u.ctl 0).reg 4 = 10 ∧ (u.ctl 0).reg 5 = 1 ∧ True)) ∨
    ((u.ctl 0).pc = 15 ∧ (u.ctl 0).reg 2 = 0 ∧ TermMsgFrozen u ∧
        u.ref.ended 0 = false ∧
        ((u.ctl 0).reg 3 ≤ 10 ∧ (u.ctl 0).reg 4 = 10 ∧ (u.ctl 0).reg 5 = 1 ∧ True)) ∨
    ((u.ctl 0).pc = 16 ∧ (u.ctl 0).reg 2 = 0 ∧ TermMsgFrozen u ∧
        u.ref.ended 0 = false ∧
        ((u.ctl 0).reg 3 ≤ 10 ∧ (u.ctl 0).reg 4 = 10 ∧ (u.ctl 0).reg 5 = 1 ∧
          (u.ctl 0).reg 6 = 10 - (u.ctl 0).reg 3)) ∨
    ((u.ctl 0).pc = 17 ∧ True ∧ TermMsgFrozen u ∧
        u.ref.ended 0 = false ∧
        ((u.ctl 0).reg 3 ≤ 10 ∧ (u.ctl 0).reg 4 = 10 ∧ (u.ctl 0).reg 5 = 1 ∧ True)) ∨
    ((u.ctl 0).pc = 17 ∧ True ∧ TermMsgFrozen u ∧
        u.ref.ended 0 = true ∧
        ((u.ctl 0).reg 3 ≤ 10 ∧ (u.ctl 0).reg 4 = 10 ∧ (u.ctl 0).reg 5 = 1 ∧ True)))

/-- The start state of `p_term` keeps the invariant, at the ask. -/
theorem termInv_init {M : CodeModel} (hE : M.elaborate = elaborateText) :
    TermInv (M.init p_term) := by
  have hinit : M.init p_term =
      codeInit (elaborateText p_term) (fun _ => 0) none := by
    simp only [CodeModel.init, CodeModel.initDom, term_code_eq hE, pTerm_text.2.2.2.2]
    have hdom : domainsOfText p_term = fun _ => 0 := by
      funext c
      simp only [p_term, domainsOfText_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne]
      simp only [pTermD]
      rfl
    rw [hdom]
  rw [hinit]
  refine ⟨refCore_init, fun c _ => rfl, fun c _ => rfl, rfl, rfl, Or.inl ⟨?_, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl⟩⟩⟩
  show (Ctl.init (elaborateText p_term) 0).pc = 7
  simp only [Ctl.init, term_entry_elab]
/-- The frozen message register is transported by a control-equal successor
    with at least the same received answers. -/
theorem termMsgFrozen_of_ctl_received {u v : CSys} (h : TermMsgFrozen u)
    (hctl0 : v.ctl 0 = u.ctl 0)
    (hrcv : ∀ p, p ∈ u.ref.received → p ∈ v.ref.received) :
    TermMsgFrozen v := by
  show (v.ctl 0).msg 1 = none ∨ _
  rcases h with h | ⟨m, hm, hmem, hqid⟩
  · exact Or.inl (by rw [hctl0]; exact h)
  · exact Or.inr ⟨m, by rw [hctl0]; exact hm, hrcv _ hmem, hqid⟩

/-- The invariant is preserved by a successor with the same control and ended
    flags and at least the same received answers, over a core reference state. -/
theorem invTerm_of_ctl_received {u v : CSys} (hu : TermInv u) (hctl : v.ctl = u.ctl)
    (hended : ∀ c, v.ref.ended c = u.ref.ended c)
    (hrcv : ∀ p, p ∈ u.ref.received → p ∈ v.ref.received) (hcore : RefCore v.ref) :
    TermInv v := by
  obtain ⟨_, hctlOther, hendedOther, hreg0, hreg1, hphase⟩ := hu
  have hctl0 : v.ctl 0 = u.ctl 0 := congrFun hctl 0
  have hfrozen : TermMsgFrozen u → TermMsgFrozen v :=
    fun h => termMsgFrozen_of_ctl_received h hctl0 hrcv
  refine ⟨hcore, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rw [hctl]
    exact hctlOther c hc
  · intro c hc
    rw [hended]
    exact hendedOther c hc
  · rw [hctl0]
    exact hreg0
  · rw [hctl0]
    exact hreg1
  · rcases hphase with ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, h6⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, h6⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, h6⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, h6⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, hreg2, hmsg, hend, h3, h4, h5, h6⟩ |
      ⟨hpc, -, hmsg, hend, h3, h4, h5, -⟩ |
      ⟨hpc, -, hmsg, hend, h3, h4, h5, -⟩
    · exact Or.inl ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact hreg2,
        by rw [hctl0]; exact hmsg, by rw [hended 0]; exact hend,
        by rw [hctl0]; exact h3, by rw [hctl0]; exact h4,
        by rw [hctl0]; exact h5, by rw [hctl0]; exact h6⟩
    · exact Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact hreg2,
        by rw [hctl0]; exact hmsg, by rw [hended 0]; exact hend,
        by rw [hctl0]; exact h3, by rw [hctl0]; exact h4,
        by rw [hctl0]; exact h5, by rw [hctl0]; exact h6⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact hreg2,
        by rw [hctl0]; exact hmsg, by rw [hended 0]; exact hend,
        by rw [hctl0]; exact h3, by rw [hctl0]; exact h4,
        by rw [hctl0]; exact h5, by rw [hctl0]; exact h6⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact hreg2, by rw [hctl0]; exact hmsg, by rw [hended 0]; exact hend,
        by rw [hctl0]; exact h3, by rw [hctl0]; exact h4,
        by rw [hctl0]; exact h5, by rw [hctl0]; exact h6⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact hreg2, hfrozen hmsg, by rw [hended 0]; exact hend,
        by rw [hctl0]; exact h3, by rw [hctl0]; exact h4,
        by rw [hctl0]; exact h5, True.intro⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact hreg2, hfrozen hmsg, by rw [hended 0]; exact hend,
        by rw [hctl0]; exact h3, by rw [hctl0]; exact h4,
        by rw [hctl0]; exact h5, True.intro⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact hreg2, hfrozen hmsg, by rw [hended 0]; exact hend,
        by rw [hctl0]; exact h3, by rw [hctl0]; exact h4,
        by rw [hctl0]; exact h5, True.intro⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact hreg2, hfrozen hmsg,
        by rw [hended 0]; exact hend, by rw [hctl0]; exact h3,
        by rw [hctl0]; exact h4, by rw [hctl0]; exact h5, True.intro⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact hreg2, hfrozen hmsg,
        by rw [hended 0]; exact hend, by rw [hctl0]; exact h3,
        by rw [hctl0]; exact h4, by rw [hctl0]; exact h5, True.intro⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact hreg2, hfrozen hmsg,
        by rw [hended 0]; exact hend, by rw [hctl0]; exact h3,
        by rw [hctl0]; exact h4, by rw [hctl0]; exact h5,
        by rw [hctl0]; exact h6⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, True.intro, hfrozen hmsg,
        by rw [hended 0]; exact hend, by rw [hctl0]; exact h3,
        by rw [hctl0]; exact h4, by rw [hctl0]; exact h5, True.intro⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (⟨by rw [hctl0]; exact hpc, True.intro, hfrozen hmsg,
        by rw [hended 0]; exact hend, by rw [hctl0]; exact h3,
        by rw [hctl0]; exact h4, by rw [hctl0]; exact h5, True.intro⟩)))))))))))

end Gabbro.Core.Goal.M1
