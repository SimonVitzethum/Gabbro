module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Code and declaration facts of `p_guess`, and its reachable-state
  invariant: context `0` walks its eleven addresses in order, registers
  `0` and `1` staying `0` (so both takes read the newest answer to
  question `0`, as the register operands name it), register `2` holding
  the first taken payload, register `3` the second, register `7` the
  constant `2`, and register `6` first their sum, then its remainder
  modulo `2`.
-/

/-- The code of `p_guess` under any model with the trusted elaboration. -/
theorem guess_code_eq {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.code p_guess = elaborateText p_guess := by
  have hdev : devicesOfText p_guess = [] := by
    simp only [devicesOfText, pGuess_text.1, pGuessD]
    rfl
  simp only [CodeModel.code, hE, hdev, Gabbro.Core.LibAB.withDevices]

/-- The instruction at each address of `p_guess`. -/
theorem guess_instr_elab : ∀ pc, (elaborateText p_guess).instr pc =
    if pc = 3 then some (.ask 0)
    else if pc = 4 then some (.take 1 0)
    else if pc = 5 then some (.msgPayload 2 1)
    else if pc = 6 then some (.ask 1)
    else if pc = 7 then some (.take 1 1)
    else if pc = 8 then some (.msgPayload 3 1)
    else if pc = 9 then some (.const 7 2)
    else if pc = 10 then some (.arith .add 6 2 3)
    else if pc = 11 then some (.arith .mod 6 6 7)
    else if pc = 12 then some (.send 0 6 0 0 false none)
    else if pc = 13 then some .stop
    else none := by
  intro pc
  by_cases h3 : pc = 3
  · subst h3
    have hs : pGuessS[0]? = some (.ask (.num 0)) := by
      simp only [pGuessS, List.getElem?_cons_zero]
    have h := pGuess_code 0 _ hs
    simp only [↓reduceIte]
    exact h
  · by_cases h4 : pc = 4
    · subst h4
      have hs : pGuessS[1]? = some (.take (.num 1) (.num 0)) := by
        simp only [pGuessS, List.getElem?_cons_succ, List.getElem?_cons_zero]
      have h := pGuess_code 1 _ hs
      have hlen : pGuessD.length + 1 = 4 := rfl
      rw [hlen] at h
      simp only [h3, ↓reduceIte]
      exact h
    · by_cases h5 : pc = 5
      · subst h5
        have hs : pGuessS[2]? = some (.msgPayload (.num 2) (.num 1)) := by
          simp only [pGuessS, List.getElem?_cons_succ, List.getElem?_cons_zero]
        have h := pGuess_code 2 _ hs
        have hlen : pGuessD.length + 2 = 5 := rfl
        rw [hlen] at h
        simp only [h3, h4, ↓reduceIte]
        exact h
      · by_cases h6 : pc = 6
        · subst h6
          have hs : pGuessS[3]? = some (.ask (.num 1)) := by
            simp only [pGuessS, List.getElem?_cons_succ, List.getElem?_cons_zero]
          have h := pGuess_code 3 _ hs
          have hlen : pGuessD.length + 3 = 6 := rfl
          rw [hlen] at h
          simp only [h3, h4, h5, ↓reduceIte]
          exact h
        · by_cases h7 : pc = 7
          · subst h7
            have hs : pGuessS[4]? = some (.take (.num 1) (.num 1)) := by
              simp only [pGuessS, List.getElem?_cons_succ, List.getElem?_cons_zero]
            have h := pGuess_code 4 _ hs
            have hlen : pGuessD.length + 4 = 7 := rfl
            rw [hlen] at h
            simp only [h3, h4, h5, h6, ↓reduceIte]
            exact h
          · by_cases h8 : pc = 8
            · subst h8
              have hs : pGuessS[5]? = some (.msgPayload (.num 3) (.num 1)) := by
                simp only [pGuessS, List.getElem?_cons_succ, List.getElem?_cons_zero]
              have h := pGuess_code 5 _ hs
              have hlen : pGuessD.length + 5 = 8 := rfl
              rw [hlen] at h
              simp only [h3, h4, h5, h6, h7, ↓reduceIte]
              exact h
            · by_cases h9 : pc = 9
              · subst h9
                have hs : pGuessS[6]? = some (.const (.num 7) 2) := by
                  simp only [pGuessS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                have h := pGuess_code 6 _ hs
                have hlen : pGuessD.length + 6 = 9 := rfl
                rw [hlen] at h
                simp only [h3, h4, h5, h6, h7, h8, ↓reduceIte]
                exact h
              · by_cases h10 : pc = 10
                · subst h10
                  have hs : pGuessS[7]? = some (.arith .add (.num 6) (.num 2) (.num 3)) := by
                    simp only [pGuessS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                  have h := pGuess_code 7 _ hs
                  have hlen : pGuessD.length + 7 = 10 := rfl
                  rw [hlen] at h
                  simp only [h3, h4, h5, h6, h7, h8, h9, ↓reduceIte]
                  exact h
                · by_cases h11 : pc = 11
                  · subst h11
                    have hs : pGuessS[8]? = some (.arith .mod (.num 6) (.num 6) (.num 7)) := by
                      simp only [pGuessS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                    have h := pGuess_code 8 _ hs
                    have hlen : pGuessD.length + 8 = 11 := rfl
                    rw [hlen] at h
                    simp only [h3, h4, h5, h6, h7, h8, h9, h10, ↓reduceIte]
                    exact h
                  · by_cases h12 : pc = 12
                    · subst h12
                      have hs : pGuessS[9]? =
                          some (.send (.num 0) (.num 6) 0 0 false none) := by
                        simp only [pGuessS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                      have h := pGuess_code 9 _ hs
                      have hlen : pGuessD.length + 9 = 12 := rfl
                      rw [hlen] at h
                      simp only [h3, h4, h5, h6, h7, h8, h9, h10, h11, ↓reduceIte]
                      exact h
                    · by_cases h13 : pc = 13
                      · subst h13
                        have hs : pGuessS[10]? = some .stop := by
                          simp only [pGuessS, List.getElem?_cons_succ,
                            List.getElem?_cons_zero]
                        have h := pGuess_code 10 _ hs
                        have hlen : pGuessD.length + 10 = 13 := rfl
                        rw [hlen] at h
                        simp only [h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ↓reduceIte]
                        exact h
                      · simp only [h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, ↓reduceIte]
                        by_cases hlt : pc < 3
                        · have hdlen : pGuessD.length = 3 := rfl
                          have h := elaborateText_printTextOf_instr_header
                            (ds := pGuessD) (ss := pGuessS) pGuess_textOk pGuess_ne
                            (j := pc) (by rw [hdlen]; exact hlt)
                          exact h
                        · have hge : 14 ≤ pc := by omega
                          have hlen : (placed p_guess).length = 14 := by
                            show (placed (printTextOf pGuessD pGuessS)).length = 14
                            rw [placed_printTextOf pGuess_textOk pGuess_ne]
                            simp only [List.length_map, List.length_range, pGuessD, pGuessS,
                              List.length_cons, List.length_nil]
                          have hnone : (placed p_guess)[pc]? = none :=
                            List.getElem?_eq_none_iff.mpr (by rw [hlen]; omega)
                          show ((placed p_guess)[pc]?).bind Prod.fst = none
                          rw [hnone]
                          rfl

/-- Every context enters `p_guess` at its first body address `3`. -/
theorem guess_entry_elab : ∀ c, (elaborateText p_guess).entry c = 3 := by
  intro c
  have h := entry_printTextOf_default pGuess_declPrintable pGuess_textOk pGuess_ne c (by rfl)
  have hdlen : pGuessD.length = 3 := rfl
  rw [hdlen] at h
  exact h

/-- No context is outside in `p_guess`. -/
theorem guess_decl_outside : ∀ c, (Decl.ofText p_guess).outside c = false := by
  intro c
  simp only [p_guess, decl_outside_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
  simp only [pGuessD]
  rfl

/-- Every answer to `p_guess` carries label `0`. -/
theorem guess_decl_qlabel : ∀ q, (Decl.ofText p_guess).qlabel q = 0 := by
  intro q
  simp only [p_guess, decl_qlabel_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
  simp only [pGuessD]
  rfl

/-- The reachable-state invariant of `p_guess` (both takes name register
    `1`, whose value stays `0`, so both message loads read the newest
    answer to question `0`). -/
def InvGuess (u : CSys) : Prop :=
  RefCore u.ref ∧ (∀ c, c ≠ 0 → u.ctl c = Ctl.init (elaborateText p_guess) c) ∧
  (∀ c, c ≠ 0 → u.ref.ended c = false) ∧ (u.ctl 0).reg 0 = 0 ∧ (u.ctl 0).reg 1 = 0 ∧
  (((u.ctl 0).pc = 3 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧
      (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).msg 1 = none ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 4 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧
      (u.ctl 0).reg 7 = 0 ∧ (u.ctl 0).msg 1 = none ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 5 ∧ (u.ctl 0).reg 2 = 0 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧
      (u.ctl 0).reg 7 = 0 ∧ MsgFrozenQ 0 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 6 ∧ (u.ctl 0).reg 2 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧
      (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧ (u.ctl 0).reg 7 = 0 ∧
      MsgFrozenQ 0 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 7 ∧ (u.ctl 0).reg 2 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧
      (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧ (u.ctl 0).reg 7 = 0 ∧
      MsgFrozenQ 0 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 8 ∧ RegFrozenQ 0 2 u ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).reg 6 = 0 ∧
      (u.ctl 0).reg 7 = 0 ∧ MsgFrozenQ 0 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 9 ∧ RegFrozenQ 0 2 u ∧
      (u.ctl 0).reg 3 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧ (u.ctl 0).reg 6 = 0 ∧
      (u.ctl 0).reg 7 = 0 ∧ MsgFrozenQ 0 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 10 ∧ RegFrozenQ 0 2 u ∧
      (u.ctl 0).reg 3 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧ (u.ctl 0).reg 6 = 0 ∧
      (u.ctl 0).reg 7 = 2 ∧ MsgFrozenQ 0 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 11 ∧ RegFrozenQ 0 2 u ∧
      (u.ctl 0).reg 3 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧
      (u.ctl 0).reg 6 = ((u.ctl 0).reg 2 + (u.ctl 0).reg 3) % 2 ^ 64 ∧
      (u.ctl 0).reg 7 = 2 ∧ MsgFrozenQ 0 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 12 ∧ RegFrozenQ 0 2 u ∧
      (u.ctl 0).reg 3 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧
      (u.ctl 0).reg 6 = (((u.ctl 0).reg 2 + (u.ctl 0).reg 3) % 2 ^ 64 %
        (u.ctl 0).reg 7) % 2 ^ 64 ∧
      (u.ctl 0).reg 7 = 2 ∧ MsgFrozenQ 0 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 13 ∧ RegFrozenQ 0 2 u ∧
      (u.ctl 0).reg 3 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧
      (u.ctl 0).reg 6 = (((u.ctl 0).reg 2 + (u.ctl 0).reg 3) % 2 ^ 64 %
        (u.ctl 0).reg 7) % 2 ^ 64 ∧
      (u.ctl 0).reg 7 = 2 ∧ MsgFrozenQ 0 u ∧ u.ref.ended 0 = false ∧ True) ∨
    ((u.ctl 0).pc = 13 ∧ RegFrozenQ 0 2 u ∧
      (u.ctl 0).reg 3 = ((u.ctl 0).msg 1).elim 0 Msg.payload ∧
      (u.ctl 0).reg 6 = (((u.ctl 0).reg 2 + (u.ctl 0).reg 3) % 2 ^ 64 %
        (u.ctl 0).reg 7) % 2 ^ 64 ∧
      (u.ctl 0).reg 7 = 2 ∧ MsgFrozenQ 0 u ∧ u.ref.ended 0 = true ∧ True))

/-- The start state of `p_guess` keeps the invariant, at the first ask. -/
theorem invGuess_init {M : CodeModel} (hE : M.elaborate = elaborateText) :
    InvGuess (M.init p_guess) := by
  have hinit : M.init p_guess =
      codeInit (elaborateText p_guess) (fun _ => 0) none := by
    simp only [CodeModel.init, CodeModel.initDom, guess_code_eq hE, pGuess_text.2.2.2.2]
    have hdom : domainsOfText p_guess = fun _ => 0 := by
      funext c
      simp only [p_guess, domainsOfText_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
      simp only [pGuessD]
      rfl
    rw [hdom]
  rw [hinit]
  refine ⟨refCore_init, fun c _ => rfl, fun c _ => rfl, rfl, rfl, Or.inl ⟨?_, rfl, rfl, rfl,
    rfl, rfl, rfl, True.intro⟩⟩
  show (Ctl.init (elaborateText p_guess) 0).pc = 3
  simp only [Ctl.init, guess_entry_elab]

/-- The invariant is preserved by a successor with the same control and
    ended flags and at least the same received answers, over a core
    reference state. -/
theorem invGuess_of_ctl_received {u v : CSys} (hu : InvGuess u) (hctl : v.ctl = u.ctl)
    (hended : ∀ c, v.ref.ended c = u.ref.ended c)
    (hrcv : ∀ p, p ∈ u.ref.received → p ∈ v.ref.received) (hcore : RefCore v.ref) :
    InvGuess v := by
  have hmsgT : ∀ q, MsgFrozenQ q u → MsgFrozenQ q v := by
    intro q hq
    rcases hq with h1 | ⟨m, hm, hmem, hqid⟩
    · exact Or.inl (by rw [congrFun hctl 0]; exact h1)
    · exact Or.inr ⟨m, by rw [congrFun hctl 0]; exact hm, hrcv _ hmem, hqid⟩
  have hregT : ∀ q r, RegFrozenQ q r u → RegFrozenQ q r v := by
    intro q r hr
    rcases hr with h1 | ⟨m, hmem, hqid, hreg⟩
    · exact Or.inl (by rw [congrFun hctl 0]; exact h1)
    · exact Or.inr ⟨m, hrcv _ hmem, hqid, by rw [congrFun hctl 0]; exact hreg⟩
  obtain ⟨_, hctlOther, hendedOther, hreg0, hreg1, hphase⟩ := hu
  have hctl0 : v.ctl 0 = u.ctl 0 := congrFun hctl 0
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
  · rcases hphase with ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩ | ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩ |
      ⟨hpc, h2, h3, h6, h7, hm, hend, -⟩
    · exact Or.inl ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact h2,
        by rw [hctl0]; exact h3, by rw [hctl0]; exact h6, by rw [hctl0]; exact h7,
        by rw [hctl0]; exact hm, by rw [hended]; exact hend, True.intro⟩
    · exact Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact h2,
        by rw [hctl0]; exact h3, by rw [hctl0]; exact h6, by rw [hctl0]; exact h7,
        by rw [hctl0]; exact hm, by rw [hended]; exact hend, True.intro⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, by rw [hctl0]; exact h2,
        by rw [hctl0]; exact h3, by rw [hctl0]; exact h6, by rw [hctl0]; exact h7,
        hmsgT 0 hm, by rw [hended]; exact hend, True.intro⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact h2, by rw [hctl0]; exact h3, by rw [hctl0]; exact h6,
        by rw [hctl0]; exact h7, hmsgT 0 hm, by rw [hended]; exact hend, True.intro⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        by rw [hctl0]; exact h2, by rw [hctl0]; exact h3, by rw [hctl0]; exact h6,
        by rw [hctl0]; exact h7, hmsgT 0 hm, by rw [hended]; exact hend, True.intro⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        hregT 0 2 h2, by rw [hctl0]; exact h3, by rw [hctl0]; exact h6,
        by rw [hctl0]; exact h7, hmsgT 0 hm, by rw [hended]; exact hend, True.intro⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc,
        hregT 0 2 h2, by rw [hctl0]; exact h3, by rw [hctl0]; exact h6,
        by rw [hctl0]; exact h7, hmsgT 0 hm, by rw [hended]; exact hend, True.intro⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hctl0]; exact hpc, hregT 0 2 h2, by rw [hctl0]; exact h3, by rw [hctl0]; exact h6,
        by rw [hctl0]; exact h7, hmsgT 0 hm, by rw [hended]; exact hend, True.intro⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by rw [hctl0]; exact hpc, hregT 0 2 h2, by rw [hctl0]; exact h3,
        by rw [hctl0]; exact h6, by rw [hctl0]; exact h7, hmsgT 0 hm,
        by rw [hended]; exact hend, True.intro⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by rw [hctl0]; exact hpc, hregT 0 2 h2, by rw [hctl0]; exact h3,
        by rw [hctl0]; exact h6, by rw [hctl0]; exact h7, hmsgT 0 hm,
        by rw [hended]; exact hend, True.intro⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by rw [hctl0]; exact hpc, hregT 0 2 h2, by rw [hctl0]; exact h3,
        by rw [hctl0]; exact h6, by rw [hctl0]; exact h7, hmsgT 0 hm,
        by rw [hended]; exact hend, True.intro⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by rw [hctl0]; exact hpc, hregT 0 2 h2, by rw [hctl0]; exact h3,
        by rw [hctl0]; exact h6, by rw [hctl0]; exact h7, hmsgT 0 hm,
        by rw [hended]; exact hend, True.intro⟩))))))))))

/-- The invariant after a crash: the start phase. -/
theorem invGuess_crash {u : CSys} (hu : InvGuess u) :
    InvGuess ⟨Step.apply u.ref .crash, Ctl.init (elaborateText p_guess),
      u.uarch, u.timeline⟩ := by
  obtain ⟨hcore, -, -, -, -, -⟩ := hu
  refine ⟨refCore_crash hcore, fun c _ => rfl, fun c _ => rfl, rfl, rfl,
    Or.inl ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, True.intro⟩⟩
  show (Ctl.init (elaborateText p_guess) 0).pc = 3
  simp only [Ctl.init, guess_entry_elab]

end Gabbro.Core.Goal.M1
