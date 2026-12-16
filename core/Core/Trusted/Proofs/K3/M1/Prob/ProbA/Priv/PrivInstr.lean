module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.CoreInv

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Code facts of `p_priv`: the instruction at each address. The header has
  four lines (`privacy`, two `random`, `os 1`), so the body starts at
  address `4`; the question numbers live in the dedicated registers
  `7`, `8`, `9`, set by the first three `const`s.
-/

/-- The code of `p_priv` under any model with the trusted elaboration. -/
theorem priv_code_eq {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.code p_priv = elaborateText p_priv := by
  have hdev : devicesOfText p_priv = [] := by
    simp only [devicesOfText, pPriv_text.1, pPrivD]
    rfl
  simp only [CodeModel.code, hE, hdev, Gabbro.Core.LibAB.withDevices]

/-- The instruction at each address of `p_priv`. -/
theorem priv_instr_elab : ∀ pc, (elaborateText p_priv).instr pc =
    if pc = 4 then some (.const 7 0)
    else if pc = 5 then some (.const 8 1)
    else if pc = 6 then some (.const 9 2)
    else if pc = 7 then some (.ask 7)
    else if pc = 8 then some (.take 1 7)
    else if pc = 9 then some (.msgPayload 2 1)
    else if pc = 10 then some (.ask 8)
    else if pc = 11 then some (.take 1 8)
    else if pc = 12 then some (.msgPayload 3 1)
    else if pc = 13 then some (.ask 9)
    else if pc = 14 then some (.take 1 9)
    else if pc = 15 then some (.msgPayload 4 1)
    else if pc = 16 then some (.arith .land 5 2 8)
    else if pc = 17 then some (.arith .lor 5 5 4)
    else if pc = 18 then some (.arith .land 6 3 5)
    else if pc = 19 then some (.const 0 0)
    else if pc = 20 then some (.const 1 0)
    else if pc = 21 then some (.const 5 0)
    else if pc = 22 then some (.const 2 0)
    else if pc = 23 then some (.const 3 0)
    else if pc = 24 then some (.const 4 0)
    else if pc = 25 then some (.const 7 0)
    else if pc = 26 then some (.const 8 0)
    else if pc = 27 then some (.const 9 0)
    else if pc = 28 then some (.send 0 6 0 0 false none)
    else if pc = 29 then some .stop
    else none := by
  intro pc
  by_cases h4 : pc = 4
  · subst h4
    have hs : pPrivS[0]? = some (.const (.num 7) 0) := by
      simp only [pPrivS, List.getElem?_cons_zero]
    have h := pPriv_code 0 _ hs
    simp only [↓reduceIte]
    exact h
  · by_cases h5 : pc = 5
    · subst h5
      have hs : pPrivS[1]? = some (.const (.num 8) 1) := by
        simp only [pPrivS, List.getElem?_cons_succ, List.getElem?_cons_zero]
      have h := pPriv_code 1 _ hs
      have hlen : pPrivD.length + 1 = 5 := rfl
      rw [hlen] at h
      simp only [h4, ↓reduceIte]
      exact h
    · by_cases h6 : pc = 6
      · subst h6
        have hs : pPrivS[2]? = some (.const (.num 9) 2) := by
          simp only [pPrivS, List.getElem?_cons_succ, List.getElem?_cons_zero]
        have h := pPriv_code 2 _ hs
        have hlen : pPrivD.length + 2 = 6 := rfl
        rw [hlen] at h
        simp only [h4, h5, ↓reduceIte]
        exact h
      · by_cases h7 : pc = 7
        · subst h7
          have hs : pPrivS[3]? = some (.ask (.num 7)) := by
            simp only [pPrivS, List.getElem?_cons_succ, List.getElem?_cons_zero]
          have h := pPriv_code 3 _ hs
          have hlen : pPrivD.length + 3 = 7 := rfl
          rw [hlen] at h
          simp only [h4, h5, h6, ↓reduceIte]
          exact h
        · by_cases h8 : pc = 8
          · subst h8
            have hs : pPrivS[4]? = some (.take (.num 1) (.num 7)) := by
              simp only [pPrivS, List.getElem?_cons_succ, List.getElem?_cons_zero]
            have h := pPriv_code 4 _ hs
            have hlen : pPrivD.length + 4 = 8 := rfl
            rw [hlen] at h
            simp only [h4, h5, h6, h7, ↓reduceIte]
            exact h
          · by_cases h9 : pc = 9
            · subst h9
              have hs : pPrivS[5]? = some (.msgPayload (.num 2) (.num 1)) := by
                simp only [pPrivS, List.getElem?_cons_succ, List.getElem?_cons_zero]
              have h := pPriv_code 5 _ hs
              have hlen : pPrivD.length + 5 = 9 := rfl
              rw [hlen] at h
              simp only [h4, h5, h6, h7, h8, ↓reduceIte]
              exact h
            · by_cases h10 : pc = 10
              · subst h10
                have hs : pPrivS[6]? = some (.ask (.num 8)) := by
                  simp only [pPrivS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                have h := pPriv_code 6 _ hs
                have hlen : pPrivD.length + 6 = 10 := rfl
                rw [hlen] at h
                simp only [h4, h5, h6, h7, h8, h9, ↓reduceIte]
                exact h
              · by_cases h11 : pc = 11
                · subst h11
                  have hs : pPrivS[7]? = some (.take (.num 1) (.num 8)) := by
                    simp only [pPrivS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                  have h := pPriv_code 7 _ hs
                  have hlen : pPrivD.length + 7 = 11 := rfl
                  rw [hlen] at h
                  simp only [h4, h5, h6, h7, h8, h9, h10, ↓reduceIte]
                  exact h
                · by_cases h12 : pc = 12
                  · subst h12
                    have hs : pPrivS[8]? = some (.msgPayload (.num 3) (.num 1)) := by
                      simp only [pPrivS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                    have h := pPriv_code 8 _ hs
                    have hlen : pPrivD.length + 8 = 12 := rfl
                    rw [hlen] at h
                    simp only [h4, h5, h6, h7, h8, h9, h10, h11, ↓reduceIte]
                    exact h
                  · by_cases h13 : pc = 13
                    · subst h13
                      have hs : pPrivS[9]? = some (.ask (.num 9)) := by
                        simp only [pPrivS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                      have h := pPriv_code 9 _ hs
                      have hlen : pPrivD.length + 9 = 13 := rfl
                      rw [hlen] at h
                      simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12, ↓reduceIte]
                      exact h
                    · by_cases h14 : pc = 14
                      · subst h14
                        have hs : pPrivS[10]? = some (.take (.num 1) (.num 9)) := by
                          simp only [pPrivS, List.getElem?_cons_succ, List.getElem?_cons_zero]
                        have h := pPriv_code 10 _ hs
                        have hlen : pPrivD.length + 10 = 14 := rfl
                        rw [hlen] at h
                        simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, ↓reduceIte]
                        exact h
                      · by_cases h15 : pc = 15
                        · subst h15
                          have hs : pPrivS[11]? = some (.msgPayload (.num 4) (.num 1)) := by
                            simp only [pPrivS, List.getElem?_cons_succ,
                              List.getElem?_cons_zero]
                          have h := pPriv_code 11 _ hs
                          have hlen : pPrivD.length + 11 = 15 := rfl
                          rw [hlen] at h
                          simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
                            ↓reduceIte]
                          exact h
                        · by_cases h16 : pc = 16
                          · subst h16
                            have hs : pPrivS[12]? =
                                some (.arith .land (.num 5) (.num 2) (.num 8)) := by
                              simp only [pPrivS, List.getElem?_cons_succ,
                                List.getElem?_cons_zero]
                            have h := pPriv_code 12 _ hs
                            have hlen : pPrivD.length + 12 = 16 := rfl
                            rw [hlen] at h
                            simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
                              h15, ↓reduceIte]
                            exact h
                          · by_cases h17 : pc = 17
                            · subst h17
                              have hs : pPrivS[13]? =
                                  some (.arith .lor (.num 5) (.num 5) (.num 4)) := by
                                simp only [pPrivS, List.getElem?_cons_succ,
                                  List.getElem?_cons_zero]
                              have h := pPriv_code 13 _ hs
                              have hlen : pPrivD.length + 13 = 17 := rfl
                              rw [hlen] at h
                              simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
                                h15, h16, ↓reduceIte]
                              exact h
                            · by_cases h18 : pc = 18
                              · subst h18
                                have hs : pPrivS[14]? =
                                    some (.arith .land (.num 6) (.num 3) (.num 5)) := by
                                  simp only [pPrivS, List.getElem?_cons_succ,
                                    List.getElem?_cons_zero]
                                have h := pPriv_code 14 _ hs
                                have hlen : pPrivD.length + 14 = 18 := rfl
                                rw [hlen] at h
                                simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
                                  h15, h16, h17, ↓reduceIte]
                                exact h
                              · by_cases h19 : pc = 19
                                · subst h19
                                  have hs : pPrivS[15]? = some (.const (.num 0) 0) := by
                                    simp only [pPrivS, List.getElem?_cons_succ,
                                      List.getElem?_cons_zero]
                                  have h := pPriv_code 15 _ hs
                                  have hlen : pPrivD.length + 15 = 19 := rfl
                                  rw [hlen] at h
                                  simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
                                    h14, h15, h16, h17, h18, ↓reduceIte]
                                  exact h
                                · by_cases h20 : pc = 20
                                  · subst h20
                                    have hs : pPrivS[16]? = some (.const (.num 1) 0) := by
                                      simp only [pPrivS, List.getElem?_cons_succ,
                                        List.getElem?_cons_zero]
                                    have h := pPriv_code 16 _ hs
                                    have hlen : pPrivD.length + 16 = 20 := rfl
                                    rw [hlen] at h
                                    simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
                                      h14, h15, h16, h17, h18, h19, ↓reduceIte]
                                    exact h
                                  · by_cases h21 : pc = 21
                                    · subst h21
                                      have hs : pPrivS[17]? = some (.const (.num 5) 0) := by
                                        simp only [pPrivS, List.getElem?_cons_succ,
                                          List.getElem?_cons_zero]
                                      have h := pPriv_code 17 _ hs
                                      have hlen : pPrivD.length + 17 = 21 := rfl
                                      rw [hlen] at h
                                      simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
                                        h14, h15, h16, h17, h18, h19, h20, ↓reduceIte]
                                      exact h
                                    · by_cases h22 : pc = 22
                                      · subst h22
                                        have hs : pPrivS[18]? = some (.const (.num 2) 0) := by
                                          simp only [pPrivS, List.getElem?_cons_succ,
                                            List.getElem?_cons_zero]
                                        have h := pPriv_code 18 _ hs
                                        have hlen : pPrivD.length + 18 = 22 := rfl
                                        rw [hlen] at h
                                        simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12,
                                          h13, h14, h15, h16, h17, h18, h19, h20, h21,
                                          ↓reduceIte]
                                        exact h
                                      · by_cases h23 : pc = 23
                                        · subst h23
                                          have hs : pPrivS[19]? = some (.const (.num 3) 0) := by
                                            simp only [pPrivS, List.getElem?_cons_succ,
                                              List.getElem?_cons_zero]
                                          have h := pPriv_code 19 _ hs
                                          have hlen : pPrivD.length + 19 = 23 := rfl
                                          rw [hlen] at h
                                          simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12,
                                            h13, h14, h15, h16, h17, h18, h19, h20, h21, h22,
                                            ↓reduceIte]
                                          exact h
                                        · by_cases h24 : pc = 24
                                          · subst h24
                                            have hs : pPrivS[20]? =
                                                some (.const (.num 4) 0) := by
                                              simp only [pPrivS, List.getElem?_cons_succ,
                                                List.getElem?_cons_zero]
                                            have h := pPriv_code 20 _ hs
                                            have hlen : pPrivD.length + 20 = 24 := rfl
                                            rw [hlen] at h
                                            simp only [h4, h5, h6, h7, h8, h9, h10, h11,
                                              h12, h13, h14, h15, h16, h17, h18, h19, h20,
                                              h21, h22, h23, ↓reduceIte]
                                            exact h
                                          · by_cases h25 : pc = 25
                                            · subst h25
                                              have hs : pPrivS[21]? =
                                                  some (.const (.num 7) 0) := by
                                                simp only [pPrivS, List.getElem?_cons_succ,
                                                  List.getElem?_cons_zero]
                                              have h := pPriv_code 21 _ hs
                                              have hlen : pPrivD.length + 21 = 25 := rfl
                                              rw [hlen] at h
                                              simp only [h4, h5, h6, h7, h8, h9, h10, h11,
                                                h12, h13, h14, h15, h16, h17, h18, h19, h20,
                                                h21, h22, h23, h24, ↓reduceIte]
                                              exact h
                                            · by_cases h26 : pc = 26
                                              · subst h26
                                                have hs : pPrivS[22]? =
                                                    some (.const (.num 8) 0) := by
                                                  simp only [pPrivS, List.getElem?_cons_succ,
                                                    List.getElem?_cons_zero]
                                                have h := pPriv_code 22 _ hs
                                                have hlen : pPrivD.length + 22 = 26 := rfl
                                                rw [hlen] at h
                                                simp only [h4, h5, h6, h7, h8, h9, h10,
                                                  h11, h12, h13, h14, h15, h16, h17, h18,
                                                  h19, h20, h21, h22, h23, h24, h25,
                                                  ↓reduceIte]
                                                exact h
                                              · by_cases h27 : pc = 27
                                                · subst h27
                                                  have hs : pPrivS[23]? =
                                                      some (.const (.num 9) 0) := by
                                                    simp only [pPrivS,
                                                      List.getElem?_cons_succ,
                                                      List.getElem?_cons_zero]
                                                  have h := pPriv_code 23 _ hs
                                                  have hlen : pPrivD.length + 23 = 27 := rfl
                                                  rw [hlen] at h
                                                  simp only [h4, h5, h6, h7, h8, h9, h10,
                                                    h11, h12, h13, h14, h15, h16, h17, h18,
                                                    h19, h20, h21, h22, h23, h24, h25, h26,
                                                    ↓reduceIte]
                                                  exact h
                                                · by_cases h28 : pc = 28
                                                  · subst h28
                                                    have hs : pPrivS[24]? =
                                                        some (.send (.num 0) (.num 6) 0 0 false
                                                          none) := by
                                                      simp only [pPrivS,
                                                        List.getElem?_cons_succ,
                                                        List.getElem?_cons_zero]
                                                    have h := pPriv_code 24 _ hs
                                                    have hlen : pPrivD.length + 24 = 28 := rfl
                                                    rw [hlen] at h
                                                    simp only [h4, h5, h6, h7, h8, h9,
                                                      h10, h11, h12, h13, h14, h15, h16, h17,
                                                      h18, h19, h20, h21, h22, h23, h24, h25,
                                                      h26, h27, ↓reduceIte]
                                                    exact h
                                                  · by_cases h29 : pc = 29
                                                    · subst h29
                                                      have hs : pPrivS[25]? = some .stop := by
                                                        simp only [pPrivS,
                                                          List.getElem?_cons_succ,
                                                          List.getElem?_cons_zero]
                                                      have h := pPriv_code 25 _ hs
                                                      have hlen : pPrivD.length + 25 = 29 := rfl
                                                      rw [hlen] at h
                                                      simp only [h4, h5, h6, h7, h8, h9,
                                                        h10, h11, h12, h13, h14, h15, h16,
                                                        h17, h18, h19, h20, h21, h22, h23,
                                                        h24, h25, h26, h27, h28, ↓reduceIte]
                                                      exact h
                                                    · simp only [h4, h5, h6, h7, h8, h9, h10,
                                                        h11, h12, h13, h14, h15, h16, h17,
                                                        h18, h19, h20, h21, h22, h23, h24,
                                                        h25, h26, h27, h28, h29, ↓reduceIte]
                                                      by_cases hlt : pc < 4
                                                      · have hdlen : pPrivD.length = 4 := rfl
                                                        have h :=
                                                          elaborateText_printTextOf_instr_header
                                                          (ds := pPrivD) (ss := pPrivS)
                                                          pPriv_textOk pPriv_ne (j := pc)
                                                          (by rw [hdlen]; exact hlt)
                                                        exact h
                                                      · have hge : 30 ≤ pc := by omega
                                                        have hlen : (placed p_priv).length =
                                                            30 := by
                                                          show (placed (printTextOf pPrivD
                                                            pPrivS)).length = 30
                                                          rw [placed_printTextOf
                                                            pPriv_textOk pPriv_ne]
                                                          simp only [List.length_map,
                                                            List.length_range, pPrivD, pPrivS,
                                                            List.length_cons,
                                                            List.length_nil]
                                                        have hnone : (placed p_priv)[pc]? =
                                                            none :=
                                                          List.getElem?_eq_none_iff.mpr
                                                            (by rw [hlen]; omega)
                                                        show ((placed p_priv)[pc]?).bind
                                                            Prod.fst = none
                                                        rw [hnone]
                                                        rfl

/-- Every context enters `p_priv` at its first body address `4`. -/
theorem priv_entry_elab : ∀ c, (elaborateText p_priv).entry c = 4 := by
  intro c
  have h := entry_printTextOf_default pPriv_declPrintable pPriv_textOk pPriv_ne c (by rfl)
  have hdlen : pPrivD.length = 4 := rfl
  rw [hdlen] at h
  exact h

end Gabbro.Core.Goal.M1
