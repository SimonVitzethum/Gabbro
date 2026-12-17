module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.Code
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref

/-!
  The instruction cases of `p_guess` in its repaired text (assignment K3-W7,
  continued): the body starts at address `10` and holds eighteen lines.
-/

/-- Every instruction of `p_guess` is one of its eighteen body lines. -/
theorem pGuess_instr_cases {M : CodeModel} (hE : M.elaborate = elaborateText) {pc : Nat}
    {i : Instr} (hi : (M.code p_guess).instr pc = some i) :
    (pc = 10 ∧ i = .const 7 0) ∨ (pc = 11 ∧ i = .const 8 1) ∨
      (pc = 12 ∧ i = .ask 7) ∨ (pc = 13 ∧ i = .take 1 7) ∨
      (pc = 14 ∧ i = .msgPayload 2 1) ∨ (pc = 15 ∧ i = .ask 8) ∨
      (pc = 16 ∧ i = .take 1 8) ∨ (pc = 17 ∧ i = .msgPayload 3 1) ∨
      (pc = 18 ∧ i = .arith .add 6 2 3) ∨ (pc = 19 ∧ i = .arith .land 6 6 8) ∨
      (pc = 20 ∧ i = .const 0 0) ∨ (pc = 21 ∧ i = .const 1 0) ∨
      (pc = 22 ∧ i = .const 2 0) ∨ (pc = 23 ∧ i = .const 3 0) ∨
      (pc = 24 ∧ i = .const 7 0) ∨ (pc = 25 ∧ i = .const 8 0) ∨
      (pc = 26 ∧ i = .send 0 6 0 0 false none) ∨ (pc = 27 ∧ i = .stop) := by
  rw [pGuess_code_eq hE, p_guess] at hi
  obtain ⟨k, s, hpc, hs, hi2⟩ :=
    instr_cases_gen pGuess_code pGuess_textOk pGuess_ne hi
  have hk : k < 18 := by
    by_contra hc
    have hlen : pGuessS.length = 18 := rfl
    have hle : pGuessS.length ≤ k := by omega
    rw [List.getElem?_eq_none_iff.mpr hle] at hs
    cases hs
  interval_cases k
  · have hs0 : pGuessS[0]? = some (.const (.num 7) 0) := rfl
    rw [hs0] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 10 := by omega
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs1 : pGuessS[1]? = some (.const (.num 8) 1) := rfl
    rw [hs1] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 11 := by omega
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs2 : pGuessS[2]? = some (.ask (.num 7)) := rfl
    rw [hs2] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 12 := by omega
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs3 : pGuessS[3]? = some (.take (.num 1) (.num 7)) := rfl
    rw [hs3] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 13 := by omega
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs4 : pGuessS[4]? = some (.msgPayload (.num 2) (.num 1)) := rfl
    rw [hs4] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 14 := by omega
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs5 : pGuessS[5]? = some (.ask (.num 8)) := rfl
    rw [hs5] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 15 := by omega
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs6 : pGuessS[6]? = some (.take (.num 1) (.num 8)) := rfl
    rw [hs6] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 16 := by omega
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs7 : pGuessS[7]? = some (.msgPayload (.num 3) (.num 1)) := rfl
    rw [hs7] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 17 := by omega
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs8 : pGuessS[8]? = some (.arith .add (.num 6) (.num 2) (.num 3)) := rfl
    rw [hs8] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 18 := by omega
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs9 : pGuessS[9]? = some (.arith .land (.num 6) (.num 6) (.num 8)) := rfl
    rw [hs9] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 19 := by omega
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs10 : pGuessS[10]? = some (.const (.num 0) 0) := rfl
    rw [hs10] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 20 := by omega
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs11 : pGuessS[11]? = some (.const (.num 1) 0) := rfl
    rw [hs11] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 21 := by omega
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs12 : pGuessS[12]? = some (.const (.num 2) 0) := rfl
    rw [hs12] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 22 := by omega
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs13 : pGuessS[13]? = some (.const (.num 3) 0) := rfl
    rw [hs13] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 23 := by omega
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs14 : pGuessS[14]? = some (.const (.num 7) 0) := rfl
    rw [hs14] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 24 := by omega
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs15 : pGuessS[15]? = some (.const (.num 8) 0) := rfl
    rw [hs15] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 25 := by omega
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]
  · have hs16 : pGuessS[16]? = some (.send (.num 0) (.num 6) 0 0 false none) := rfl
    rw [hs16] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 26 := by omega
    simp only [hpc', hi2, Option.map_none, eq_self_iff_true, and_true, true_or, or_true]
  · have hs17 : pGuessS[17]? = some .stop := rfl
    rw [hs17] at hs
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [pGuessD, List.length_cons, List.length_nil] at hpc
    simp only [elaborateStmt, elaborateOperand] at hi2
    have hpc' : pc = 27 := by omega
    simp only [hpc', hi2, eq_self_iff_true, and_true, true_or, or_true]

end Gabbro.Core.Goal.M1.ProbB
