module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Term.TermSegMain
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Term.TermProb
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The probabilistic guarantee of `p_term`: its declarations and selected
  rows, and the bound itself: every reached history takes at most `65`
  acting steps in its segment, so not ending within `1000` steps has
  probability `0` and the expected acting steps are at most `1000`.
-/

/-- The termination declaration of `p_term` holds only of context `0`. -/
theorem term_decl_terminates_case : ∀ c, (Decl.ofText p_term).terminates c = true →
    c = 0 := by
  intro c hc
  have h : (Decl.ofText p_term).terminates c = (0 == c) := by
    simp only [p_term, decl_terminates_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne]
    simp only [pTermD, List.any_cons, List.any_nil, Bool.false_or, Bool.or_false]
  rw [h] at hc
  simp only [beq_iff_eq] at hc
  exact hc.symm

/-- The expectation declaration of `p_term` holds only of context `0`, with
    bound `1000`. -/
theorem term_decl_expected_case : ∀ c b, (Decl.ofText p_term).expected c = some b →
    c = 0 ∧ b = 1000 := by
  intro c b hb
  have h : (Decl.ofText p_term).expected c = if 0 = c then some 1000 else none := by
    simp only [p_term, decl_expected_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne]
    simp only [pTermD]
    rfl
  rw [h] at hb
  by_cases hc0 : 0 = c
  · rw [if_pos hc0] at hb
    simp only [Option.some.injEq] at hb
    exact ⟨hc0.symm, hb.symm⟩
  · rw [if_neg hc0] at hb
    cases hb

/-- `p_term` declares no ending bound. -/
theorem term_decl_ends_empty : (Decl.ofText p_term).ends = [] := by
  simp only [p_term, decl_ends_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne]
  simp only [pTermD]
  rfl

/-- The remaining declarations of `p_term`: no privacy or guessing bound,
    no faults declaration, not deterministic. -/
theorem term_decl_rest : (∀ q, (Decl.ofText p_term).privacy q = none) ∧
    (∀ q, (Decl.ofText p_term).guess q = none) ∧
    (Decl.ofText p_term).faults = none ∧ (Decl.ofText p_term).deterministic = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q
    simp only [p_term, decl_privacy_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne]
    simp only [pTermD]
    rfl
  · intro q
    simp only [p_term, decl_guess_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne]
    simp only [pTermD]
    rfl
  · simp only [p_term, decl_faults_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne]
    simp only [pTermD]
    rfl
  · simp only [p_term, decl_deterministic_printTextOf pTerm_declPrintable pTerm_textOk pTerm_ne]
    simp only [pTermD]
    rfl

/-- Every instruction of `p_term`. -/
theorem term_instr_cases : ∀ pc i, (elaborateText p_term).instr pc = some i →
    (pc = 7 ∧ i = .ask 0) ∨ (pc = 8 ∧ i = .const 3 0) ∨
    (pc = 9 ∧ i = .const 4 10) ∨ (pc = 10 ∧ i = .const 5 1) ∨
    (pc = 11 ∧ i = .take 1 0) ∨ (pc = 12 ∧ i = .msgPayload 2 1) ∨
    (pc = 13 ∧ i = .branch 2 17) ∨ (pc = 14 ∧ i = .arith .add 3 3 5) ∨
    (pc = 15 ∧ i = .arith .sub 6 4 3) ∨ (pc = 16 ∧ i = .branch 6 11) ∨
    (pc = 17 ∧ i = .stop) := by
  intro pc i hi
  rw [term_instr_elab] at hi
  by_cases hlt : pc < 18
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
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, hi⟩))))))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, hi.symm⟩))))))))))
        | cases hi
  · have n3 : ¬ pc = 7 := by omega
    have n4 : ¬ pc = 8 := by omega
    have n5 : ¬ pc = 9 := by omega
    have n6 : ¬ pc = 10 := by omega
    have n7 : ¬ pc = 11 := by omega
    have n8 : ¬ pc = 12 := by omega
    have n9 : ¬ pc = 13 := by omega
    have n10 : ¬ pc = 14 := by omega
    have n11 : ¬ pc = 15 := by omega
    have n12 : ¬ pc = 16 := by omega
    have n13 : ¬ pc = 17 := by omega
    rw [if_neg n3, if_neg n4, if_neg n5, if_neg n6, if_neg n7, if_neg n8, if_neg n9,
      if_neg n10, if_neg n11, if_neg n12, if_neg n13] at hi
    cases hi

/-- The rows `p_term` selects: the forced rows `7` and `3` only. -/
theorem term_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_term = [7, 3, 18, 17] := by
  have hcode : M.code p_term = elaborateText p_term := term_code_eq hE
  have hmac : ¬ ((∃ pc r k d pu, (M.code p_term).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p_term).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p_term).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p_term).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p_term).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (rw [hcode] at hpc;
        obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
          ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
          ⟨-, hcontra⟩ | ⟨-, hcontra⟩) := term_instr_cases pc _ hpc <;>
          cases hcontra)
  have hct : ¬ ∃ pc r a b, (M.code p_term).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    rw [hcode] at hpc
    obtain (⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
      ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ | ⟨-, hcontra⟩ |
      ⟨-, hcontra⟩ | ⟨-, hcontra⟩) := term_instr_cases pc _ hpc <;>
      cases hcontra
  have hblind : ¬ ((S.osCatalogue (osOfText p_term)).map fun c => c.io.blind).getD false =
      true := by
    have h0 : (S.osCatalogue (osOfText p_term)).map (fun c => c.io.blind) = some false := by
      rw [pTerm_text.2.2.1]
      rfl
    rw [h0]
    exact Bool.false_ne_true
  have hf' : (M.decl p_term).faults = none := term_decl_rest.2.2.1
  simp only [CodeModel.rowsOf, pTerm_text.2.1, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos hf', List.append_nil, List.cons_append, List.nil_append]

/-- Hardware satisfying the rows of `p_term` has neither fault kind. -/
theorem term_rowsHold_faultfree {M : CodeModel} {h : Hw} (hE : M.elaborate = elaborateText)
    (hr : M.rowsHold p_term h) : h.faults = false ∧ h.cpuFaults = false := by
  have h7 : (catalogue 7).holds h := hr.1 7 (by
    rw [term_rowsOf hE]
    exact List.mem_cons_self)
  have h3 : (catalogue 3).holds h := hr.1 3 (by
    rw [term_rowsOf hE]
    exact List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨h3, h7⟩

open Classical in
/-- The probabilistic guarantees of `p_term`. -/
theorem k3m1_term_probGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_term h) (ℓ : Nat) :
    ProbGuarantees (M.code p_term) (M.decl p_term) h (M.init p_term) ℓ := by
  obtain ⟨hf, hc⟩ := term_rowsHold_faultfree hE hrows
  have h17 : h.freshRandom = true := hrows.1 17 (by
    rw [term_rowsOf hE]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hcode : M.code p_term = elaborateText p_term := term_code_eq hE
  have hdecl : M.decl p_term = Decl.ofText p_term := rfl
  rw [hcode, hdecl]
  refine ⟨?_, ?_⟩
  · intro q ws hq hne
    rw [term_decl_random_cases] at hq
    by_cases hq0 : q = 0
    · rw [if_pos hq0] at hq
      subst hq
      exact Nat.succ_pos _
    · rw [if_neg hq0] at hq
      exact absurd hq.symm hne
  · intro A hValid hOnce
    have hValidM : A.ValidF true (M.code p_term) (M.decl p_term) h (M.init p_term) := by
      rw [h17] at hValid
      rw [hcode, hdecl]
      exact hValid
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c n p r hmem k
      rw [term_decl_ends_empty] at hmem
      cases hmem
    · intro c ht ε hε
      have hc0 : c = 0 := term_decl_terminates_case c ht
      subst hc0
      refine ⟨1000, fun k => ?_⟩
      have hP : ∀ hh, ReachedF true (Decl.ofText p_term) (M.init p_term) A hh →
          ¬ StepsWithoutEnd (elaborateText p_term) (Decl.ofText p_term) h (M.init p_term) 0
            1000 (beforeHw hh) := by
        intro hh hr hW
        have hseg := term_segInv hE hf hc hValidM hr
        obtain ⟨hinv, hbound, hendMem, hnoPre⟩ := hseg
        rcases hW.1 with hacts | ⟨ch', hmem, c0, vv, d, cell, w, rd, hform⟩ | hnoProg
        · omega
        · exact hnoPre ch' hmem c0 0 vv d cell w rd hform
        · by_cases hendseg :
              (lastState (M.init p_term) (beforeHw hh)).ref.ended 0 = true
          · obtain ⟨ch', hmem, vv, d, cell, w, rd, hform⟩ := hendMem hendseg
            exact hW.2 ch' hmem vv d cell w rd hform
          · have hendF : (lastState (M.init p_term) (beforeHw hh)).ref.ended 0 = false := by
              cases hb : (lastState (M.init p_term) (beforeHw hh)).ref.ended 0 with
              | false => rfl
              | true => exact absurd hb hendseg
            exact hnoProg (term_progressEnabled hf hc _ _ hinv hendF le_rfl)
      rw [h17, Gabbro.Core.Goal.M1.ProbFresh.probOfF_true]
      exact le_trans (probOf_le_of_none_reached hP k) hε.le
    · intro c b hb k
      obtain ⟨rfl, rfl⟩ := term_decl_expected_case c b hb
      rw [h17, Gabbro.Core.Goal.M1.ProbFresh.expOfF_true]
      refine expOf_le_of_reached (decl := Decl.ofText p_term) (u₀ := M.init p_term) (A := A)
        (f := fun hh => (actsCount 0 (beforeHw hh) : ℚ)) (B := 1000) ?_ ?_ k [] ReachedG.nil
      · norm_num
      · intro hh hr
        have hseg := term_segInv hE hf hc hValidM hr
        have hbound := hseg.2.1
        have h65 : actsCount 0 (beforeHw hh) ≤ 65 := by omega
        exact_mod_cast le_trans h65 (by omega : (65 : Nat) ≤ 1000)
    · intro q p r A' hpriv
      have h1 := term_decl_rest.1 q
      rw [h1] at hpriv
      cases hpriv
    · intro q p r b hguess
      have h1 := term_decl_rest.2.1 q
      rw [h1] at hguess
      cases hguess

end Gabbro.Core.Goal.M1
