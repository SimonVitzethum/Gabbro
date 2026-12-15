module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.Code
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref

/-!
  The instruction cases of `p_term`, `p_priv` and `p_guess` (assignment K3-W8), from the
  generic body-line form of `Code.lean`.
-/

/-- Every instruction of `p_term` is one of its eleven body lines. -/
theorem pTerm_instr_cases {M : CodeModel} (hE : M.elaborate = elaborateText) {pc : Nat}
    {i : Instr} (hi : (M.code p_term).instr pc = some i) :
    (pc = 3 ∧ i = .ask 0) ∨ (pc = 4 ∧ i = .const 3 0) ∨
      (pc = 5 ∧ i = .const 4 10) ∨ (pc = 6 ∧ i = .const 5 1) ∨
      (pc = 7 ∧ i = .take 1 0) ∨ (pc = 8 ∧ i = .msgPayload 2 1) ∨
      (pc = 9 ∧ i = .branch 2 13) ∨ (pc = 10 ∧ i = .arith .add 3 3 5) ∨
      (pc = 11 ∧ i = .arith .sub 6 4 3) ∨ (pc = 12 ∧ i = .branch 6 7) ∨
      (pc = 13 ∧ i = .stop) := by
  rw [pTerm_code_eq hE, p_term] at hi
  obtain ⟨k, s, hpc, hs, hi2⟩ :=
    instr_cases_gen pTerm_code pTerm_textOk pTerm_ne hi
  have hk : k < 11 := by
    by_contra hc
    have hlen : pTermS.length = 11 := rfl
    have hle : pTermS.length ≤ k := by omega
    rw [List.getElem?_eq_none_iff.mpr hle] at hs
    cases hs
  have hdl : pTermD.length = 3 := rfl
  interval_cases k
  · have hs0 : pTermS[0]? = some (.ask (.num 0)) := rfl
    rw [hs0] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pTermD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inl ⟨hpc, hi2⟩
  · have hs1 : pTermS[1]? = some (.const (.num 3) 0) := rfl
    rw [hs1] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pTermD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inl ⟨hpc, hi2⟩)
  · have hs2 : pTermS[2]? = some (.const (.num 4) 10) := rfl
    rw [hs2] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pTermD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩))
  · have hs3 : pTermS[3]? = some (.const (.num 5) 1) := rfl
    rw [hs3] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pTermD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩)))
  · have hs4 : pTermS[4]? = some (.take (.num 1) (.num 0)) := rfl
    rw [hs4] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pTermD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩))))
  · have hs5 : pTermS[5]? = some (.msgPayload (.num 2) (.num 1)) := rfl
    rw [hs5] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pTermD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩)))))
  · have hs6 : pTermS[6]? = some (.branch (.num 2) 13) := rfl
    rw [hs6] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pTermD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩))))))
  · have hs7 : pTermS[7]? = some (.arith .add (.num 3) (.num 3) (.num 5)) := rfl
    rw [hs7] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pTermD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩)))))))
  · have hs8 : pTermS[8]? = some (.arith .sub (.num 6) (.num 4) (.num 3)) := rfl
    rw [hs8] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pTermD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc,
      hi2⟩))))))))
  · have hs9 : pTermS[9]? = some (.branch (.num 6) 7) := rfl
    rw [hs9] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pTermD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hpc, hi2⟩)))))))))
  · have hs10 : pTermS[10]? = some .stop := rfl
    rw [hs10] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pTermD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hpc, hi2⟩)))))))))

/-- Every instruction of `p_priv` is one of its thirteen body lines. -/
theorem pPriv_instr_cases {M : CodeModel} (hE : M.elaborate = elaborateText) {pc : Nat}
    {i : Instr} (hi : (M.code p_priv).instr pc = some i) :
    (pc = 3 ∧ i = .ask 0) ∨ (pc = 4 ∧ i = .take 1 0) ∨
      (pc = 5 ∧ i = .msgPayload 2 1) ∨ (pc = 6 ∧ i = .ask 1) ∨
      (pc = 7 ∧ i = .take 1 1) ∨ (pc = 8 ∧ i = .msgPayload 3 1) ∨
      (pc = 9 ∧ i = .ask 2) ∨ (pc = 10 ∧ i = .take 1 2) ∨
      (pc = 11 ∧ i = .msgPayload 4 1) ∨ (pc = 12 ∧ i = .arith .lor 5 2 4) ∨
      (pc = 13 ∧ i = .arith .land 6 3 5) ∨
      (pc = 14 ∧ i = .send 0 6 0 0 false none) ∨ (pc = 15 ∧ i = .stop) := by
  rw [pPriv_code_eq hE, p_priv] at hi
  obtain ⟨k, s, hpc, hs, hi2⟩ :=
    instr_cases_gen pPriv_code pPriv_textOk pPriv_ne hi
  have hk : k < 13 := by
    by_contra hc
    have hlen : pPrivS.length = 13 := rfl
    have hle : pPrivS.length ≤ k := by omega
    rw [List.getElem?_eq_none_iff.mpr hle] at hs
    cases hs
  interval_cases k
  · have hs0 : pPrivS[0]? = some (.ask (.num 0)) := rfl
    rw [hs0] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inl ⟨hpc, hi2⟩
  · have hs1 : pPrivS[1]? = some (.take (.num 1) (.num 0)) := rfl
    rw [hs1] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inl ⟨hpc, hi2⟩)
  · have hs2 : pPrivS[2]? = some (.msgPayload (.num 2) (.num 1)) := rfl
    rw [hs2] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩))
  · have hs3 : pPrivS[3]? = some (.ask (.num 1)) := rfl
    rw [hs3] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩)))
  · have hs4 : pPrivS[4]? = some (.take (.num 1) (.num 1)) := rfl
    rw [hs4] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩))))
  · have hs5 : pPrivS[5]? = some (.msgPayload (.num 3) (.num 1)) := rfl
    rw [hs5] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩)))))
  · have hs6 : pPrivS[6]? = some (.ask (.num 2)) := rfl
    rw [hs6] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩))))))
  · have hs7 : pPrivS[7]? = some (.take (.num 1) (.num 2)) := rfl
    rw [hs7] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩)))))))
  · have hs8 : pPrivS[8]? = some (.msgPayload (.num 4) (.num 1)) := rfl
    rw [hs8] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc,
      hi2⟩))))))))
  · have hs9 : pPrivS[9]? = some (.arith .lor (.num 5) (.num 2) (.num 4)) := rfl
    rw [hs9] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hpc, hi2⟩)))))))))
  · have hs10 : pPrivS[10]? = some (.arith .land (.num 6) (.num 3) (.num 5)) := rfl
    rw [hs10] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨hpc, hi2⟩))))))))))
  · have hs11 : pPrivS[11]? = some (.send (.num 0) (.num 6) 0 0 false none) := rfl
    rw [hs11] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨hpc, hi2⟩)))))))))))
  · have hs12 : pPrivS[12]? = some .stop := rfl
    rw [hs12] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr ⟨hpc, hi2⟩)))))))))))

/-- Every instruction of `p_guess` is one of its eleven body lines. -/
theorem pGuess_instr_cases {M : CodeModel} (hE : M.elaborate = elaborateText) {pc : Nat}
    {i : Instr} (hi : (M.code p_guess).instr pc = some i) :
    (pc = 3 ∧ i = .ask 0) ∨ (pc = 4 ∧ i = .take 1 0) ∨
      (pc = 5 ∧ i = .msgPayload 2 1) ∨ (pc = 6 ∧ i = .ask 1) ∨
      (pc = 7 ∧ i = .take 1 1) ∨ (pc = 8 ∧ i = .msgPayload 3 1) ∨
      (pc = 9 ∧ i = .const 7 2) ∨ (pc = 10 ∧ i = .arith .add 6 2 3) ∨
      (pc = 11 ∧ i = .arith .mod 6 6 7) ∨
      (pc = 12 ∧ i = .send 0 6 0 0 false none) ∨ (pc = 13 ∧ i = .stop) := by
  rw [pGuess_code_eq hE, p_guess] at hi
  obtain ⟨k, s, hpc, hs, hi2⟩ :=
    instr_cases_gen pGuess_code pGuess_textOk pGuess_ne hi
  have hk : k < 11 := by
    by_contra hc
    have hlen : pGuessS.length = 11 := rfl
    have hle : pGuessS.length ≤ k := by omega
    rw [List.getElem?_eq_none_iff.mpr hle] at hs
    cases hs
  interval_cases k
  · have hs0 : pGuessS[0]? = some (.ask (.num 0)) := rfl
    rw [hs0] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inl ⟨hpc, hi2⟩
  · have hs1 : pGuessS[1]? = some (.take (.num 1) (.num 0)) := rfl
    rw [hs1] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inl ⟨hpc, hi2⟩)
  · have hs2 : pGuessS[2]? = some (.msgPayload (.num 2) (.num 1)) := rfl
    rw [hs2] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩))
  · have hs3 : pGuessS[3]? = some (.ask (.num 1)) := rfl
    rw [hs3] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩)))
  · have hs4 : pGuessS[4]? = some (.take (.num 1) (.num 1)) := rfl
    rw [hs4] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩))))
  · have hs5 : pGuessS[5]? = some (.msgPayload (.num 3) (.num 1)) := rfl
    rw [hs5] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩)))))
  · have hs6 : pGuessS[6]? = some (.const (.num 7) 2) := rfl
    rw [hs6] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩))))))
  · have hs7 : pGuessS[7]? = some (.arith .add (.num 6) (.num 2) (.num 3)) := rfl
    rw [hs7] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩)))))))
  · have hs8 : pGuessS[8]? = some (.arith .mod (.num 6) (.num 6) (.num 7)) := rfl
    rw [hs8] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc,
      hi2⟩))))))))
  · have hs9 : pGuessS[9]? = some (.send (.num 0) (.num 6) 0 0 false none) := rfl
    rw [hs9] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hpc, hi2⟩)))))))))
  · have hs10 : pGuessS[10]? = some .stop := rfl
    rw [hs10] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hpc, hi2⟩)))))))))

end Gabbro.Core.Goal.M1.ProbB
