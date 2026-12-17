module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.Code
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref

/-!
  The instruction cases of `p_term` and `p_priv` (assignment K3-W8; `p_guess` is in
  `Code3.lean`), from the generic body-line form of `Code.lean`.
-/

/-- Every instruction of `p_term` is one of its eleven body lines. -/
theorem pTerm_instr_cases {M : CodeModel} (hE : M.elaborate = elaborateText) {pc : Nat}
    {i : Instr} (hi : (M.code p_term).instr pc = some i) :
    (pc = 7 ∧ i = .ask 0) ∨ (pc = 8 ∧ i = .const 3 0) ∨
      (pc = 9 ∧ i = .const 4 10) ∨ (pc = 10 ∧ i = .const 5 1) ∨
      (pc = 11 ∧ i = .take 1 0) ∨ (pc = 12 ∧ i = .msgPayload 2 1) ∨
      (pc = 13 ∧ i = .branch 2 17) ∨ (pc = 14 ∧ i = .arith .add 3 3 5) ∨
      (pc = 15 ∧ i = .arith .sub 6 4 3) ∨ (pc = 16 ∧ i = .branch 6 11) ∨
      (pc = 17 ∧ i = .stop) := by
  rw [pTerm_code_eq hE, p_term] at hi
  obtain ⟨k, s, hpc, hs, hi2⟩ :=
    instr_cases_gen pTerm_code pTerm_textOk pTerm_ne hi
  have hk : k < 11 := by
    by_contra hc
    have hlen : pTermS.length = 11 := rfl
    have hle : pTermS.length ≤ k := by omega
    rw [List.getElem?_eq_none_iff.mpr hle] at hs
    cases hs
  have hdl : pTermD.length = 7 := rfl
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
  · have hs6 : pTermS[6]? = some (.branch (.num 2) 17) := rfl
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
  · have hs9 : pTermS[9]? = some (.branch (.num 6) 11) := rfl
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

/-- Every instruction of `p_priv` is one of its twenty-six body lines. -/
theorem pPriv_instr_cases {M : CodeModel} (hE : M.elaborate = elaborateText) {pc : Nat}
    {i : Instr} (hi : (M.code p_priv).instr pc = some i) :
    (pc = 10 ∧ i = .const 7 0) ∨ (pc = 11 ∧ i = .const 8 1) ∨
      (pc = 12 ∧ i = .const 9 2) ∨ (pc = 13 ∧ i = .ask 7) ∨
      (pc = 14 ∧ i = .take 1 7) ∨ (pc = 15 ∧ i = .msgPayload 2 1) ∨
      (pc = 16 ∧ i = .ask 8) ∨ (pc = 17 ∧ i = .take 1 8) ∨
      (pc = 18 ∧ i = .msgPayload 3 1) ∨ (pc = 19 ∧ i = .ask 9) ∨
      (pc = 20 ∧ i = .take 1 9) ∨ (pc = 21 ∧ i = .msgPayload 4 1) ∨
      (pc = 22 ∧ i = .arith .land 5 2 8) ∨ (pc = 23 ∧ i = .arith .lor 5 5 4) ∨
      (pc = 24 ∧ i = .arith .land 6 3 5) ∨ (pc = 25 ∧ i = .const 0 0) ∨
      (pc = 26 ∧ i = .const 1 0) ∨ (pc = 27 ∧ i = .const 5 0) ∨
      (pc = 28 ∧ i = .const 2 0) ∨ (pc = 29 ∧ i = .const 3 0) ∨
      (pc = 30 ∧ i = .const 4 0) ∨ (pc = 31 ∧ i = .const 7 0) ∨
      (pc = 32 ∧ i = .const 8 0) ∨ (pc = 33 ∧ i = .const 9 0) ∨
      (pc = 34 ∧ i = .send 0 6 0 0 false none) ∨ (pc = 35 ∧ i = .stop) := by
  rw [pPriv_code_eq hE, p_priv] at hi
  obtain ⟨k, s, hpc, hs, hi2⟩ :=
    instr_cases_gen pPriv_code pPriv_textOk pPriv_ne hi
  have hk : k < 26 := by
    by_contra hc
    have hlen : pPrivS.length = 26 := rfl
    have hle : pPrivS.length ≤ k := by omega
    rw [List.getElem?_eq_none_iff.mpr hle] at hs
    cases hs
  interval_cases k
  · have hs0 : pPrivS[0]? = some (.const (.num 7) 0) := rfl
    rw [hs0] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inl ⟨hpc, hi2⟩
  · have hs1 : pPrivS[1]? = some (.const (.num 8) 1) := rfl
    rw [hs1] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inl ⟨hpc, hi2⟩)
  · have hs2 : pPrivS[2]? = some (.const (.num 9) 2) := rfl
    rw [hs2] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩))
  · have hs3 : pPrivS[3]? = some (.ask (.num 7)) := rfl
    rw [hs3] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩)))
  · have hs4 : pPrivS[4]? = some (.take (.num 1) (.num 7)) := rfl
    rw [hs4] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩))))
  · have hs5 : pPrivS[5]? = some (.msgPayload (.num 2) (.num 1)) := rfl
    rw [hs5] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩)))))
  · have hs6 : pPrivS[6]? = some (.ask (.num 8)) := rfl
    rw [hs6] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩))))))
  · have hs7 : pPrivS[7]? = some (.take (.num 1) (.num 8)) := rfl
    rw [hs7] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc, hi2⟩)))))))
  · have hs8 : pPrivS[8]? = some (.msgPayload (.num 3) (.num 1)) := rfl
    rw [hs8] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpc,
      hi2⟩))))))))
  · have hs9 : pPrivS[9]? = some (.ask (.num 9)) := rfl
    rw [hs9] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hpc, hi2⟩)))))))))
  · have hs10 : pPrivS[10]? = some (.take (.num 1) (.num 9)) := rfl
    rw [hs10] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨hpc, hi2⟩))))))))))
  · have hs11 : pPrivS[11]? = some (.msgPayload (.num 4) (.num 1)) := rfl
    rw [hs11] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨hpc, hi2⟩)))))))))))
  · have hs12 : pPrivS[12]? = some (.arith .land (.num 5) (.num 2) (.num 8)) := rfl
    rw [hs12] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 22 := hpc
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]

  · have hs13 : pPrivS[13]? = some (.arith .lor (.num 5) (.num 5) (.num 4)) := rfl
    rw [hs13] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 23 := hpc
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs14 : pPrivS[14]? = some (.arith .land (.num 6) (.num 3) (.num 5)) := rfl
    rw [hs14] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 24 := hpc
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs15 : pPrivS[15]? = some (.const (.num 0) 0) := rfl
    rw [hs15] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 25 := hpc
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs16 : pPrivS[16]? = some (.const (.num 1) 0) := rfl
    rw [hs16] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 26 := hpc
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs17 : pPrivS[17]? = some (.const (.num 5) 0) := rfl
    rw [hs17] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 27 := hpc
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs18 : pPrivS[18]? = some (.const (.num 2) 0) := rfl
    rw [hs18] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 28 := hpc
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs19 : pPrivS[19]? = some (.const (.num 3) 0) := rfl
    rw [hs19] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 29 := hpc
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs20 : pPrivS[20]? = some (.const (.num 4) 0) := rfl
    rw [hs20] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 30 := hpc
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs21 : pPrivS[21]? = some (.const (.num 7) 0) := rfl
    rw [hs21] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 31 := hpc
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs22 : pPrivS[22]? = some (.const (.num 8) 0) := rfl
    rw [hs22] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 32 := hpc
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs23 : pPrivS[23]? = some (.const (.num 9) 0) := rfl
    rw [hs23] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 33 := hpc
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs24 : pPrivS[24]? = some (.send (.num 0) (.num 6) 0 0 false none) := rfl
    rw [hs24] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 34 := hpc
    simp only [hpc', hi2, Option.map_none, eq_self_iff_true, and_true, true_or, or_true]
  · have hs25 : pPrivS[25]? = some .stop := rfl
    rw [hs25] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pPrivD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 35 := hpc
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]


end Gabbro.Core.Goal.M1.ProbB
