module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Guess.GuessStep
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The declarations and rows of `p_guess`, and the parts of its probabilistic
  guarantees that hold as elaborated: the random weights are positive and
  the ending, termination, expectation and guessing clauses are vacuous
  (no such declarations). The privacy clause is not proved here; see the
  report (as elaborated, both takes read the newest answer to question
  `0`, and the declared privacy bound fails for neighbours differing in
  the second answer).
-/

/-- The remaining declarations of `p_guess`. -/
theorem guess_decl_rest : (∀ c, (Decl.ofText p_guess).terminates c = false) ∧
    (∀ c, (Decl.ofText p_guess).expected c = none) ∧
    (∀ q, (Decl.ofText p_guess).privacy q = none) ∧
    (Decl.ofText p_guess).ends = [] ∧
    (Decl.ofText p_guess).faults = none ∧ (Decl.ofText p_guess).deterministic = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    simp only [p_guess, decl_terminates_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
    simp only [pGuessD]
    rfl
  · intro c
    simp only [p_guess, decl_expected_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
    simp only [pGuessD]
    rfl
  · intro q
    simp only [p_guess, decl_privacy_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
    simp only [pGuessD]
    rfl
  · simp only [p_guess, decl_ends_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
    simp only [pGuessD]
    rfl
  · simp only [p_guess, decl_faults_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
    simp only [pGuessD]
    rfl
  · simp only [p_guess, decl_deterministic_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
    simp only [pGuessD]
    rfl

/-- The random weights of `p_guess`: questions `1` and `2` are fair coins,
    every other question has no draw. -/
theorem guess_decl_random_cases : ∀ q, (Decl.ofText p_guess).random q =
    if q = 0 ∨ q = 1 then [1, 1] else [] := by
  intro q
  by_cases h0 : q = 0
  · subst h0
    simp only [if_pos (Or.inl rfl)]
    exact pGuess_decl.2.1
  · by_cases h1 : q = 1
    · subst h1
      simp only [if_pos (Or.inr rfl)]
      exact pGuess_decl.2.2
    · have hn0 : ¬ ((0 : Nat) = q) := fun h => h0 h.symm
      have hn1 : ¬ ((1 : Nat) = q) := fun h => h1 h.symm
      have hne : ¬ (q = 0 ∨ q = 1) := by
        intro h
        rcases h with h | h <;> contradiction
      simp only [if_neg hne]
      simp only [p_guess, decl_random_printTextOf pGuess_declPrintable pGuess_textOk pGuess_ne]
      simp only [pGuessD, List.foldl_cons, List.foldl_nil]
      rw [if_neg hn0, if_neg hn1]

/-- Every instruction of `p_guess`. -/
theorem guess_instr_cases : ∀ pc i, (elaborateText p_guess).instr pc = some i →
    (pc = 3 ∧ i = .ask 0) ∨ (pc = 4 ∧ i = .take 1 0) ∨
    (pc = 5 ∧ i = .msgPayload 2 1) ∨ (pc = 6 ∧ i = .ask 1) ∨
    (pc = 7 ∧ i = .take 1 1) ∨ (pc = 8 ∧ i = .msgPayload 3 1) ∨
    (pc = 9 ∧ i = .const 7 2) ∨ (pc = 10 ∧ i = .arith .add 6 2 3) ∨
    (pc = 11 ∧ i = .arith .mod 6 6 7) ∨ (pc = 12 ∧ i = .send 0 6 0 0 false none) ∨
    (pc = 13 ∧ i = .stop) := by
  intro pc i hi
  rw [guess_instr_elab] at hi
  by_cases hlt : pc < 14
  · interval_cases pc <;>
      norm_num at hi <;>
      first
        | exact Or.inl ⟨rfl, hi⟩
        | exact Or.inl ⟨rfl, hi.symm⟩
        | exact Or.inr (Or.inl ⟨rfl, hi⟩)
        | exact Or.inr (Or.inl ⟨rfl, hi.symm⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨rfl, hi⟩))
        | exact Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi⟩)))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi⟩))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi⟩)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi⟩))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi⟩)))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi⟩))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi⟩)))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, hi⟩))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, hi.symm⟩))))))))))
        | cases hi
  · have n3 : ¬ pc = 3 := by omega
    have n4 : ¬ pc = 4 := by omega
    have n5 : ¬ pc = 5 := by omega
    have n6 : ¬ pc = 6 := by omega
    have n7 : ¬ pc = 7 := by omega
    have n8 : ¬ pc = 8 := by omega
    have n9 : ¬ pc = 9 := by omega
    have n10 : ¬ pc = 10 := by omega
    have n11 : ¬ pc = 11 := by omega
    have n12 : ¬ pc = 12 := by omega
    have n13 : ¬ pc = 13 := by omega
    rw [if_neg n3, if_neg n4, if_neg n5, if_neg n6, if_neg n7, if_neg n8, if_neg n9,
      if_neg n10, if_neg n11, if_neg n12, if_neg n13] at hi
    cases hi

/-- The rows `p_guess` selects: the forced rows `7` and `3` only. -/
theorem guess_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_guess = [7, 3] := by
  have hcode : M.code p_guess = elaborateText p_guess := guess_code_eq hE
  have hmac : ¬ ((∃ pc r k d pu, (M.code p_guess).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p_guess).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p_guess).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p_guess).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p_guess).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (rw [hcode] at hpc;
        obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
          ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
          ⟨-, hcontra⟩) := guess_instr_cases pc _ hpc <;>
          cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code p_guess).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    rw [hcode] at hpc
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
      ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
      ⟨-, hcontra⟩) := guess_instr_cases pc _ hpc <;>
      cases hcontra
  have hblind : ¬ ((S.osCatalogue (osOfText p_guess)).map fun c => c.io.blind).getD false =
      true := by
    have h0 : (S.osCatalogue (osOfText p_guess)).map (fun c => c.io.blind) = some false := by
      rw [pGuess_text.2.2.1]
      rfl
    rw [h0]
    exact Bool.false_ne_true
  have hf' : (M.decl p_guess).faults = none := guess_decl_rest.2.2.2.2.1
  simp only [CodeModel.rowsOf, pGuess_text.2.1, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos hf', List.append_nil, List.cons_append, List.nil_append]

/-- Hardware satisfying the rows of `p_guess` has neither fault kind. -/
theorem guess_rowsHold_faultfree {M : CodeModel} {h : Hw} (hE : M.elaborate = elaborateText)
    (hr : M.rowsHold p_guess h) : h.faults = false ∧ h.cpuFaults = false := by
  have h7 : (catalogue 7).holds h := hr.1 7 (by
    rw [guess_rowsOf hE]
    exact List.mem_cons_self)
  have h3 : (catalogue 3).holds h := hr.1 3 (by
    rw [guess_rowsOf hE]
    exact List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨h3, h7⟩

/-- The parts of the probabilistic guarantees of `p_guess` that hold as
    elaborated: positive random weights and the vacuous ending,
    termination, expectation and guessing clauses. -/
theorem k3m1_guess_probGuarantees_rest {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_guess h) (ℓ : Nat) :
    (∀ q ws, (M.decl p_guess).random q = ws → ws ≠ [] → 0 < ws.sum) ∧
    ∀ A, A.Valid (M.code p_guess) (M.decl p_guess) h (M.init p_guess) →
      A.OncePerAsk (M.decl p_guess) (M.init p_guess) →
      (∀ c n p r, (c, n, p, r) ∈ (M.decl p_guess).ends → ∀ k,
        probOf (M.decl p_guess) (M.init p_guess) A
          (fun hh => StepsWithoutEnd (M.code p_guess) (M.decl p_guess) h (M.init p_guess)
            c n (beforeHw hh)) k ≤ 1 - (p : ℚ) / r) ∧
      (∀ c, (M.decl p_guess).terminates c = true → ∀ ε : ℚ, 0 < ε → ∃ n, ∀ k,
        probOf (M.decl p_guess) (M.init p_guess) A
          (fun hh => StepsWithoutEnd (M.code p_guess) (M.decl p_guess) h (M.init p_guess)
            c n (beforeHw hh)) k ≤ ε) ∧
      (∀ c b, (M.decl p_guess).expected c = some b → ∀ k,
        expOf (M.decl p_guess) (M.init p_guess) A
          (fun hh => (actsCount c (beforeHw hh) : ℚ)) k [] ≤ b) ∧
      (∀ q p r A', (M.decl p_guess).privacy q = some (p, r) →
        A.Blind (M.code p_guess) (M.decl p_guess) h (M.init p_guess) ℓ →
        A'.Valid (M.code p_guess) (M.decl p_guess) h (M.init p_guess) →
        A'.OncePerAsk (M.decl p_guess) (M.init p_guess) →
        A'.Blind (M.code p_guess) (M.decl p_guess) h (M.init p_guess) ℓ →
        Neighbour (M.init p_guess) q A A' →
        ∀ k (T : List (Ctx × Nat × Nat × Nat) × List Nat ×
            List ((Nat → Option Nat) × Nat) × List ((Ctx → Prop) × Nat) → Prop),
          probOf (M.decl p_guess) (M.init p_guess) A
            (fun hh => T (sendsOf hh, sendTimes h hh, sharedSeen h hh,
              enabledChanges (M.code p_guess) (M.decl p_guess) h (M.init p_guess) ℓ hh)) k ≤
            (p : ℚ) / r * probOf (M.decl p_guess) (M.init p_guess) A'
              (fun hh => T (sendsOf hh, sendTimes h hh, sharedSeen h hh,
                enabledChanges (M.code p_guess) (M.decl p_guess) h (M.init p_guess) ℓ hh)) k) := by
  refine ⟨?_, fun A _ _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro q ws hq hne
    have hq' : (Decl.ofText p_guess).random q = ws := hq
    rw [guess_decl_random_cases] at hq'
    by_cases h01 : q = 0 ∨ q = 1
    · rw [if_pos h01] at hq'
      rw [← hq']
      exact Nat.succ_pos _
    · rw [if_neg h01] at hq'
      exact absurd hq'.symm hne
  · intro c n p r hmem
    have hends : (Decl.ofText p_guess).ends = [] := guess_decl_rest.2.2.2.1
    have hmem' : (c, n, p, r) ∈ (Decl.ofText p_guess).ends := hmem
    rw [hends] at hmem'
    cases hmem'
  · intro c ht
    have h1 : (Decl.ofText p_guess).terminates c = false := guess_decl_rest.1 c
    have ht' : (Decl.ofText p_guess).terminates c = true := ht
    rw [h1] at ht'
    cases ht'
  · intro c b hb
    have h1 : (Decl.ofText p_guess).expected c = none := guess_decl_rest.2.1 c
    have hb' : (Decl.ofText p_guess).expected c = some b := hb
    rw [h1] at hb'
    cases hb'
  · intro q p r A' hb
    have h1 : (Decl.ofText p_guess).privacy q = none := guess_decl_rest.2.2.1 q
    have hb' : (Decl.ofText p_guess).privacy q = some (p, r) := hb
    rw [h1] at hb'
    cases hb'

end Gabbro.Core.Goal.M1
