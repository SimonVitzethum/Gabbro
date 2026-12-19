module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.Decl
public import Core.Trusted.Proofs.K3.M1.F1.FamB.Code

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Goal.M1.FamB

/-!
  The code facts of the four probabilistic programs over an arbitrary model elaborating
  by `elaborateText` (assumption (E)): no devices, every context entered at the first
  body line, and the instruction at every address read off from the ground facts of
  `Programs2.lean` by interval cases over the body.
-/

/-- No instruction stands past the body of a printed text. -/
theorem instr_none_tail_gen {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) {pc : Nat}
    (hpc : ds.length + ss.length ≤ pc) :
    (elaborateText (printTextOf ds ss)).instr pc = none := by
  have hlen : (placed (printTextOf ds ss)).length = ds.length + ss.length := by
    rw [placed_printTextOf hss hne]
    simp only [List.length_map, List.length_range]
  have hnone : (placed (printTextOf ds ss))[pc]? = none :=
    List.getElem?_eq_none_iff.mpr (by rw [hlen]; omega)
  simp only [elaborateText, hnone, Option.bind_none]

/-- `p_ends` declares no device. -/
theorem pEnds_devices : devicesOfText p_ends = [] := by
  rw [p_ends, devicesOfText_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
  simp only [pEndsD, List.filterMap_cons, List.filterMap_nil, List.foldl_nil]

/-- `p_term` declares no device. -/
theorem pTerm_devices : devicesOfText p_term = [] := by
  rw [p_term, devicesOfText_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne]
  simp only [pTermD, List.filterMap_cons, List.filterMap_nil, List.foldl_nil]

/-- `p_priv` declares no device. -/
theorem pPriv_devices : devicesOfText p_priv = [] := by
  rw [p_priv, devicesOfText_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne]
  simp only [pPrivD, List.filterMap_cons, List.filterMap_nil, List.foldl_nil]

/-- `p_guess` declares no device. -/
theorem pGuess_devices : devicesOfText p_guess = [] := by
  rw [p_guess, devicesOfText_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
  simp only [pGuessD, List.filterMap_cons, List.filterMap_nil, List.foldl_nil]

/-- The code of `p_ends` under an `elaborateText` model is its elaboration. -/
theorem pEnds_code_eq {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.code p_ends = elaborateText p_ends :=
  f1_code_eq_elaborate hE pEnds_devices

/-- The code of `p_term` under an `elaborateText` model is its elaboration. -/
theorem pTerm_code_eq {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.code p_term = elaborateText p_term :=
  f1_code_eq_elaborate hE pTerm_devices

/-- The code of `p_priv` under an `elaborateText` model is its elaboration. -/
theorem pPriv_code_eq {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.code p_priv = elaborateText p_priv :=
  f1_code_eq_elaborate hE pPriv_devices

/-- The code of `p_guess` under an `elaborateText` model is its elaboration. -/
theorem pGuess_code_eq {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.code p_guess = elaborateText p_guess :=
  f1_code_eq_elaborate hE pGuess_devices

/-- Every context enters `p_ends` at its first body line `2`. -/
theorem pEnds_entry {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ c, (M.code p_ends).entry c = 6 := by
  intro c
  rw [pEnds_code_eq hE, p_ends]
  have h := entry_printTextOf_default pEnds_declPrintable pEnds_textOk pEnds_ne c
    (by simp only [pEndsD, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  simp only [pEndsD, List.length_cons, List.length_nil] at h
  exact h

/-- Every context enters `p_term` at its first body line `3`. -/
theorem pTerm_entry {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ c, (M.code p_term).entry c = 7 := by
  intro c
  rw [pTerm_code_eq hE, p_term]
  have h := entry_printTextOf_default pTerm_declPrintable pTerm_textOk pTerm_ne c
    (by simp only [pTermD, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  simp only [pTermD, List.length_cons, List.length_nil] at h
  exact h

/-- Every context enters `p_priv` at its first body line `4`. -/
theorem pPriv_entry {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ c, (M.code p_priv).entry c = 10 := by
  intro c
  rw [pPriv_code_eq hE, p_priv]
  have h := entry_printTextOf_default pPriv_declPrintable pPriv_textOk pPriv_ne c
    (by simp only [pPrivD, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  simp only [pPrivD, List.length_cons, List.length_nil] at h
  exact h

/-- Every context enters `p_guess` at its first body line `4`. -/
theorem pGuess_entry {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ c, (M.code p_guess).entry c = 10 := by
  intro c
  rw [pGuess_code_eq hE, p_guess]
  have h := entry_printTextOf_default pGuess_declPrintable pGuess_textOk pGuess_ne c
    (by simp only [pGuessD, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  simp only [pGuessD, List.length_cons, List.length_nil] at h
  exact h

/-- Every instruction of `p_ends`: the write, ask, take and payload at `6, 7, 8, 9`, the
    branch at `10` to the long loop at `12`, the stop at `11`, and take, send, jump at
    `12, 13, 14`. -/
theorem pEnds_instr {M : CodeModel} (hE : M.elaborate = elaborateText) (pc : Nat) :
    (M.code p_ends).instr pc =
      if pc = 6 then some (.const 0 0)
      else if pc = 7 then some (.ask 0)
      else if pc = 8 then some (.take 1 0)
      else if pc = 9 then some (.msgPayload 2 1)
      else if pc = 10 then some (.branch 2 12)
      else if pc = 11 then some .stop
      else if pc = 12 then some (.take 1 0)
      else if pc = 13 then some (.send 0 0 0 0 false none)
      else if pc = 14 then some (.jump 12)
      else none := by
  rw [pEnds_code_eq hE, p_ends]
  by_cases h6 : pc = 6
  · subst h6
    have h := pEnds_code 0 (.const (.num 0) 0) rfl
    simp only [pEndsD, List.length_cons, List.length_nil, Nat.add_zero, elaborateStmt,
      elaborateOperand] at h
    simp only [↓reduceIte]
    exact h
  · by_cases h7 : pc = 7
    · subst h7
      have h := pEnds_code 1 (.ask (.num 0)) rfl
      simp only [pEndsD, List.length_cons, List.length_nil, elaborateStmt,
        elaborateOperand] at h
      simp only [h6, ↓reduceIte]
      exact h
    · by_cases h8 : pc = 8
      · subst h8
        have h := pEnds_code 2 (.take (.num 1) (.num 0)) rfl
        simp only [pEndsD, List.length_cons, List.length_nil, elaborateStmt,
          elaborateOperand] at h
        simp only [h6, h7, ↓reduceIte]
        exact h
      · by_cases h9 : pc = 9
        · subst h9
          have h := pEnds_code 3 (.msgPayload (.num 2) (.num 1)) rfl
          simp only [pEndsD, List.length_cons, List.length_nil, elaborateStmt,
            elaborateOperand] at h
          simp only [h6, h7, h8, ↓reduceIte]
          exact h
        · by_cases h10 : pc = 10
          · subst h10
            have h := pEnds_code 4 (.branch (.num 2) 12) rfl
            simp only [pEndsD, List.length_cons, List.length_nil, elaborateStmt,
              elaborateOperand] at h
            simp only [h6, h7, h8, h9, ↓reduceIte]
            exact h
          · by_cases h11 : pc = 11
            · subst h11
              have h := pEnds_code 5 .stop rfl
              simp only [pEndsD, List.length_cons, List.length_nil, elaborateStmt,
                elaborateOperand] at h
              simp only [h6, h7, h8, h9, h10, ↓reduceIte]
              exact h
            · by_cases h12 : pc = 12
              · subst h12
                have h := pEnds_code 6 (.take (.num 1) (.num 0)) rfl
                simp only [pEndsD, List.length_cons, List.length_nil, elaborateStmt,
                  elaborateOperand] at h
                simp only [h6, h7, h8, h9, h10, h11, ↓reduceIte]
                exact h
              · by_cases h13 : pc = 13
                · subst h13
                  have h := pEnds_code 7 (.send (.num 0) (.num 0) 0 0 false none) rfl
                  simp only [pEndsD, List.length_cons, List.length_nil, elaborateStmt,
                    elaborateOperand] at h
                  simp only [h6, h7, h8, h9, h10, h11, h12, ↓reduceIte]
                  exact h
                · by_cases h14 : pc = 14
                  · subst h14
                    have h := pEnds_code 8 (.jump 12) rfl
                    simp only [pEndsD, List.length_cons, List.length_nil, elaborateStmt,
                      elaborateOperand] at h
                    simp only [h6, h7, h8, h9, h10, h11, h12, h13, ↓reduceIte]
                    exact h
                  · simp only [h6, h7, h8, h9, h10, h11, h12, h13, h14, ↓reduceIte]
                    by_cases hlt : pc < 6
                    · exact elaborateText_printTextOf_instr_header pEnds_textOk pEnds_ne hlt
                    · have hge : pEndsD.length + pEndsS.length ≤ pc := by
                        show 6 + 9 ≤ pc
                        omega
                      exact instr_none_tail_gen pEnds_textOk pEnds_ne hge

/-- Every instruction of `p_ends` is one of its nine body lines. -/
theorem pEnds_instr_cases {M : CodeModel} (hE : M.elaborate = elaborateText) {pc : Nat}
    {i : Instr} (hi : (M.code p_ends).instr pc = some i) :
    (pc = 6 ∧ i = .const 0 0) ∨ (pc = 7 ∧ i = .ask 0) ∨
      (pc = 8 ∧ i = .take 1 0) ∨ (pc = 9 ∧ i = .msgPayload 2 1) ∨
      (pc = 10 ∧ i = .branch 2 12) ∨ (pc = 11 ∧ i = .stop) ∨
      (pc = 12 ∧ i = .take 1 0) ∨ (pc = 13 ∧ i = .send 0 0 0 0 false none) ∨
      (pc = 14 ∧ i = .jump 12) := by
  rw [pEnds_instr hE pc] at hi
  by_cases h6 : pc = 6
  · subst h6
    simp only [↓reduceIte] at hi
    exact Or.inl ⟨rfl, (Option.some.inj hi).symm⟩
  · by_cases h7 : pc = 7
    · subst h7
      simp only [h6, ↓reduceIte] at hi
      exact Or.inr (Or.inl ⟨rfl, (Option.some.inj hi).symm⟩)
    · by_cases h8 : pc = 8
      · subst h8
        simp only [h6, h7, ↓reduceIte] at hi
        exact Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj hi).symm⟩))
      · by_cases h9 : pc = 9
        · subst h9
          simp only [h6, h7, h8, ↓reduceIte] at hi
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj hi).symm⟩)))
        · by_cases h10 : pc = 10
          · subst h10
            simp only [h6, h7, h8, h9, ↓reduceIte] at hi
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
              (Option.some.inj hi).symm⟩))))
          · by_cases h11 : pc = 11
            · subst h11
              simp only [h6, h7, h8, h9, h10, ↓reduceIte] at hi
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
                (Option.some.inj hi).symm⟩)))))
            · by_cases h12 : pc = 12
              · subst h12
                simp only [h6, h7, h8, h9, h10, h11, ↓reduceIte] at hi
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
                  (Option.some.inj hi).symm⟩))))))
              · by_cases h13 : pc = 13
                · subst h13
                  simp only [h6, h7, h8, h9, h10, h11, h12, ↓reduceIte] at hi
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
                    (Option.some.inj hi).symm⟩)))))))
                · by_cases h14 : pc = 14
                  · subst h14
                    simp only [h6, h7, h8, h9, h10, h11, h12, h13, ↓reduceIte] at hi
                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,
                      (Option.some.inj hi).symm⟩)))))))
                  · simp only [h6, h7, h8, h9, h10, h11, h12, h13, h14, ↓reduceIte] at hi
                    cases hi

/-- Every instruction of a printed text stands at a body line, with the elaboration of
    that line: the generic form of the instruction cases below. -/
theorem instr_cases_gen {ds : List DeclLine} {ss : List Stmt}
    (hcode : ∀ i s, ss[i]? = some s →
      (elaborateText (printTextOf ds ss)).instr (ds.length + i) =
        some (elaborateStmt (namedRegs (printTextOf ds ss)) s))
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) {pc : Nat}
    {i : Instr} (hi : (elaborateText (printTextOf ds ss)).instr pc = some i) :
    ∃ k s, pc = ds.length + k ∧ ss[k]? = some s ∧
      i = elaborateStmt (namedRegs (printTextOf ds ss)) s := by
  by_cases hlt : pc < ds.length
  · rw [elaborateText_printTextOf_instr_header hss hne hlt] at hi
    cases hi
  · by_cases hge : ds.length + ss.length ≤ pc
    · rw [instr_none_tail_gen hss hne hge] at hi
      cases hi
    · have hk : pc - ds.length < ss.length := by omega
      obtain ⟨s, hs⟩ : ∃ s, ss[pc - ds.length]? = some s := by
        cases h : ss[pc - ds.length]? with
        | none =>
          rw [List.getElem?_eq_none_iff] at h
          omega
        | some s => exact ⟨s, rfl⟩
      refine ⟨pc - ds.length, s, by omega, hs, ?_⟩
      have h2 := hcode (pc - ds.length) s hs
      have h3 : ds.length + (pc - ds.length) = pc := by omega
      rw [h3] at h2
      rw [h2] at hi
      exact (Option.some.inj hi).symm

end Gabbro.Core.Goal.M1.ProbB
