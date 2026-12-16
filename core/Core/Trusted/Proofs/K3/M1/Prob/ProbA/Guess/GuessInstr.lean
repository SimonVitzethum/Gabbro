module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Code facts of `p_guess`: the instruction at each address. The header
  has four lines (`random`, `random`, `guess`, `os 1`), so the body
  starts at address `4`; the question numbers live in the dedicated
  registers `7` and `8`, set by the first two `const`s.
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
    if pc = 4 then some (.const 7 0)
    else if pc = 5 then some (.const 8 1)
    else if pc = 6 then some (.ask 7)
    else if pc = 7 then some (.take 1 7)
    else if pc = 8 then some (.msgPayload 2 1)
    else if pc = 9 then some (.ask 8)
    else if pc = 10 then some (.take 1 8)
    else if pc = 11 then some (.msgPayload 3 1)
    else if pc = 12 then some (.arith .add 6 2 3)
    else if pc = 13 then some (.arith .land 6 6 8)
    else if pc = 14 then some (.const 0 0)
    else if pc = 15 then some (.const 1 0)
    else if pc = 16 then some (.const 2 0)
    else if pc = 17 then some (.const 3 0)
    else if pc = 18 then some (.const 7 0)
    else if pc = 19 then some (.const 8 0)
    else if pc = 20 then some (.send 0 6 0 0 false none)
    else if pc = 21 then some .stop
    else none := by
  intro pc
  by_cases h4 : pc = 4
  · subst h4
    have hs : pGuessS[0]? = some (.const (.num 7) 0) := by
      simp only [pGuessS, List.getElem?_cons_zero]
    have h := pGuess_code 0 _ hs
    simp only [↓reduceIte]
    exact h
  · by_cases h5 : pc = 5
    · subst h5
      have hs : pGuessS[1]? = some (.const (.num 8) 1) := by
        simp only [pGuessS, List.getElem?_cons_succ, List.getElem?_cons_zero]
      have h := pGuess_code 1 _ hs
      have hlen : pGuessD.length + 1 = 5 := rfl
      rw [hlen] at h
      simp only [h4, ↓reduceIte]
      exact h
    · by_cases h6 : pc = 6
      · subst h6
        have hs : pGuessS[2]? = some (.ask (.num 7)) := by
          simp only [pGuessS, List.getElem?_cons_succ, List.getElem?_cons_zero]
        have h := pGuess_code 2 _ hs
        have hlen : pGuessD.length + 2 = 6 := rfl
        rw [hlen] at h
        simp only [h4, h5, ↓reduceIte]
        exact h
      · by_cases h7 : pc = 7
        · subst h7
          have hs : pGuessS[3]? = some (.take (.num 1) (.num 7)) := by
            simp only [pGuessS, List.getElem?_cons_succ, List.getElem?_cons_zero]
          have h := pGuess_code 3 _ hs
          have hlen : pGuessD.length + 3 = 7 := rfl
          rw [hlen] at h
          simp only [h4, h5, h6, ↓reduceIte]
          exact h
        · by_cases h8 : pc = 8
          · subst h8
            have hs : pGuessS[4]? = some (.msgPayload (.num 2) (.num 1)) := by
              simp only [pGuessS, List.getElem?_cons_succ, List.getElem?_cons_zero]
            have h := pGuess_code 4 _ hs
            have hlen : pGuessD.length + 4 = 8 := rfl
            rw [hlen] at h
            simp only [h4, h5, h6, h7, ↓reduceIte]
            exact h
          · by_cases h9 : pc = 9
            · subst h9
              have hs : pGuessS[5]? = some (.ask (.num 8)) := by
                simp only [pGuessS, List.getElem?_cons_succ, List.getElem?_cons_zero]
              have h := pGuess_code 5 _ hs
              have hlen : pGuessD.length + 5 = 9 := rfl
              rw [hlen] at h
              simp only [h4, h5, h6, h7, h8, ↓reduceIte]
              exact h
            · by_cases h10 : pc = 10
              · subst h10
                have hs : pGuessS[6]? = some (.take (.num 1) (.num 8)) := by
                  simp only [pGuessS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                have h := pGuess_code 6 _ hs
                have hlen : pGuessD.length + 6 = 10 := rfl
                rw [hlen] at h
                simp only [h4, h5, h6, h7, h8, h9, ↓reduceIte]
                exact h
              · by_cases h11 : pc = 11
                · subst h11
                  have hs : pGuessS[7]? = some (.msgPayload (.num 3) (.num 1)) := by
                    simp only [pGuessS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                  have h := pGuess_code 7 _ hs
                  have hlen : pGuessD.length + 7 = 11 := rfl
                  rw [hlen] at h
                  simp only [h4, h5, h6, h7, h8, h9, h10, ↓reduceIte]
                  exact h
                · by_cases h12 : pc = 12
                  · subst h12
                    have hs : pGuessS[8]? =
                        some (.arith .add (.num 6) (.num 2) (.num 3)) := by
                      simp only [pGuessS, List.getElem?_cons_succ,
                        List.getElem?_cons_zero]
                    have h := pGuess_code 8 _ hs
                    have hlen : pGuessD.length + 8 = 12 := rfl
                    rw [hlen] at h
                    simp only [h4, h5, h6, h7, h8, h9, h10, h11, ↓reduceIte]
                    exact h
                  · by_cases h13 : pc = 13
                    · subst h13
                      have hs : pGuessS[9]? =
                          some (.arith .land (.num 6) (.num 6) (.num 8)) := by
                        simp only [pGuessS, List.getElem?_cons_succ,
                          List.getElem?_cons_zero]
                      have h := pGuess_code 9 _ hs
                      have hlen : pGuessD.length + 9 = 13 := rfl
                      rw [hlen] at h
                      simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12, ↓reduceIte]
                      exact h
                    · by_cases h14 : pc = 14
                      · subst h14
                        have hs : pGuessS[10]? = some (.const (.num 0) 0) := by
                          simp only [pGuessS, List.getElem?_cons_succ,
                            List.getElem?_cons_zero]
                        have h := pGuess_code 10 _ hs
                        have hlen : pGuessD.length + 10 = 14 := rfl
                        rw [hlen] at h
                        simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
                          ↓reduceIte]
                        exact h
                      · by_cases h15 : pc = 15
                        · subst h15
                          have hs : pGuessS[11]? = some (.const (.num 1) 0) := by
                            simp only [pGuessS, List.getElem?_cons_succ,
                              List.getElem?_cons_zero]
                          have h := pGuess_code 11 _ hs
                          have hlen : pGuessD.length + 11 = 15 := rfl
                          rw [hlen] at h
                          simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
                            ↓reduceIte]
                          exact h
                        · by_cases h16 : pc = 16
                          · subst h16
                            have hs : pGuessS[12]? = some (.const (.num 2) 0) := by
                              simp only [pGuessS, List.getElem?_cons_succ,
                                List.getElem?_cons_zero]
                            have h := pGuess_code 12 _ hs
                            have hlen : pGuessD.length + 12 = 16 := rfl
                            rw [hlen] at h
                            simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
                              h15, ↓reduceIte]
                            exact h
                          · by_cases h17 : pc = 17
                            · subst h17
                              have hs : pGuessS[13]? = some (.const (.num 3) 0) := by
                                simp only [pGuessS, List.getElem?_cons_succ,
                                  List.getElem?_cons_zero]
                              have h := pGuess_code 13 _ hs
                              have hlen : pGuessD.length + 13 = 17 := rfl
                              rw [hlen] at h
                              simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
                                h14, h15, h16, ↓reduceIte]
                              exact h
                            · by_cases h18 : pc = 18
                              · subst h18
                                have hs : pGuessS[14]? = some (.const (.num 7) 0) := by
                                  simp only [pGuessS, List.getElem?_cons_succ,
                                    List.getElem?_cons_zero]
                                have h := pGuess_code 14 _ hs
                                have hlen : pGuessD.length + 14 = 18 := rfl
                                rw [hlen] at h
                                simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
                                  h14, h15, h16, h17, ↓reduceIte]
                                exact h
                              · by_cases h19 : pc = 19
                                · subst h19
                                  have hs : pGuessS[15]? = some (.const (.num 8) 0) := by
                                    simp only [pGuessS, List.getElem?_cons_succ,
                                      List.getElem?_cons_zero]
                                  have h := pGuess_code 15 _ hs
                                  have hlen : pGuessD.length + 15 = 19 := rfl
                                  rw [hlen] at h
                                  simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12,
                                    h13, h14, h15, h16, h17, h18, ↓reduceIte]
                                  exact h
                                · by_cases h20 : pc = 20
                                  · subst h20
                                    have hs : pGuessS[16]? =
                                        some (.send (.num 0) (.num 6) 0 0 false none) := by
                                      simp only [pGuessS, List.getElem?_cons_succ,
                                        List.getElem?_cons_zero]
                                    have h := pGuess_code 16 _ hs
                                    have hlen : pGuessD.length + 16 = 20 := rfl
                                    rw [hlen] at h
                                    simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12,
                                      h13, h14, h15, h16, h17, h18, h19, ↓reduceIte]
                                    exact h
                                  · by_cases h21 : pc = 21
                                    · subst h21
                                      have hs : pGuessS[17]? = some .stop := by
                                        simp only [pGuessS, List.getElem?_cons_succ,
                                          List.getElem?_cons_zero]
                                      have h := pGuess_code 17 _ hs
                                      have hlen : pGuessD.length + 17 = 21 := rfl
                                      rw [hlen] at h
                                      simp only [h4, h5, h6, h7, h8, h9, h10, h11,
                                        h12, h13, h14, h15, h16, h17, h18, h19, h20,
                                        ↓reduceIte]
                                      exact h
                                    · simp only [h4, h5, h6, h7, h8, h9, h10, h11,
                                        h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
                                        ↓reduceIte]
                                      by_cases hlt : pc < 4
                                      · have hdlen : pGuessD.length = 4 := rfl
                                        have h :=
                                          elaborateText_printTextOf_instr_header
                                          (ds := pGuessD) (ss := pGuessS)
                                          pGuess_textOk pGuess_ne (j := pc)
                                          (by rw [hdlen]; exact hlt)
                                        exact h
                                      · have hge : 22 ≤ pc := by omega
                                        have hlen : (placed p_guess).length = 22 := by
                                          show (placed (printTextOf pGuessD
                                            pGuessS)).length = 22
                                          rw [placed_printTextOf pGuess_textOk pGuess_ne]
                                          simp only [List.length_map, List.length_range,
                                            pGuessD, pGuessS, List.length_cons,
                                            List.length_nil]
                                        have hnone : (placed p_guess)[pc]? = none :=
                                          List.getElem?_eq_none_iff.mpr (by rw [hlen]; omega)
                                        show ((placed p_guess)[pc]?).bind Prod.fst = none
                                        rw [hnone]
                                        rfl

/-- Every context enters `p_guess` at its first body address `4`. -/
theorem guess_entry_elab : ∀ c, (elaborateText p_guess).entry c = 4 := by
  intro c
  have h := entry_printTextOf_default pGuess_declPrintable pGuess_textOk pGuess_ne c (by rfl)
  have hdlen : pGuessD.length = 4 := rfl
  rw [hdlen] at h
  exact h

end Gabbro.Core.Goal.M1
