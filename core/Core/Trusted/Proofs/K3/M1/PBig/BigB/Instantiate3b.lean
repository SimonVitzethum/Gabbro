module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB.Instantiate3a

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Assembly, part 2, of the segment instruction facts of `p_big`: the body
  addresses from 86, the full dispatch, and the instantiation of
  `PBigFacts` for the concrete text (declaration fields of `pBig_declAt`,
  hardware rows 304, 3 and 7).
-/

/-- Every instruction of `p_big` from 86 to below 107, by segment. -/
theorem pBig_instrCases_hi1_revoke {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 86 ≤ pc → pc < pBigBase + 94 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  obtain h := pBig_instrCases_revoke hM ⟨hlo, hhi⟩ hins
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩
  all_goals (repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr))

theorem pBig_instrCases_hi1_grant {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 94 ≤ pc → pc < pBigBase + 100 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  obtain h := pBig_instrCases_grant hM ⟨hlo, hhi⟩ hins
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals (repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr))

theorem pBig_instrCases_hi1_share {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 100 ≤ pc → pc < pBigBase + 107 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  obtain h := pBig_instrCases_share hM ⟨hlo, hhi⟩ hins
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals (repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr))

/-- Every instruction of `p_big` from 107 to below 127, by segment. -/

theorem pBig_instrCases_hi1 {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 86 ≤ pc → pc < pBigBase + 107 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  have hrange : (pBigBase + 86 ≤ pc ∧ pc < pBigBase + 94) ∨ (pBigBase + 94 ≤ pc ∧ pc < pBigBase + 100) ∨
    (pBigBase + 100 ≤ pc ∧ pc < pBigBase + 107) := by omega
  rcases hrange with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · exact pBig_instrCases_hi1_revoke hM pc i hlo hhi hins
  · exact pBig_instrCases_hi1_grant hM pc i hlo hhi hins
  · exact pBig_instrCases_hi1_share hM pc i hlo hhi hins

theorem pBig_instrCases_hi2_ctEq_lo {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 107 ≤ pc → pc < pBigBase + 115 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  obtain h := pBig_instrCases_ctEq hM ⟨hlo, by omega⟩ hins
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr)
  · repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr)
  · repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr)
  · repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr)
  · repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr)
  · repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr)
  · repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr)
  · repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem pBig_instrCases_hi2_ctEq_hi {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 115 ≤ pc → pc < pBigBase + 123 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  obtain h := pBig_instrCases_ctEq hM ⟨by omega, hhi⟩ hins
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr)
  · repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr)
  · repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr)
  · repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr)
  · repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr)
  · repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr)
  · repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr)
  · repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr)

theorem pBig_instrCases_hi2_ctEq {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 107 ≤ pc → pc < pBigBase + 123 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  by_cases hmid : pc < pBigBase + 115
  · exact pBig_instrCases_hi2_ctEq_lo hM pc i hlo hmid hins
  · exact pBig_instrCases_hi2_ctEq_hi hM pc i (by omega) hhi hins

theorem pBig_instrCases_hi2_released {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 123 ≤ pc → pc < pBigBase + 124 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  obtain h := pBig_instrCases_released hM ⟨hlo, hhi⟩ hins
  rcases h with ⟨rfl, rfl⟩
  all_goals (repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr))

theorem pBig_instrCases_hi2_hash {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 124 ≤ pc → pc < pBigBase + 127 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  obtain h := pBig_instrCases_hash hM ⟨hlo, hhi⟩ hins
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals (repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr))

/-- Every instruction of `p_big` from 127 to below 139, by segment. -/

theorem pBig_instrCases_hi2 {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 107 ≤ pc → pc < pBigBase + 127 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  have hrange : (pBigBase + 107 ≤ pc ∧ pc < pBigBase + 123) ∨ (pBigBase + 123 ≤ pc ∧ pc < pBigBase + 124) ∨
    (pBigBase + 124 ≤ pc ∧ pc < pBigBase + 127) := by omega
  rcases hrange with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · exact pBig_instrCases_hi2_ctEq hM pc i hlo hhi hins
  · exact pBig_instrCases_hi2_released hM pc i hlo hhi hins
  · exact pBig_instrCases_hi2_hash hM pc i hlo hhi hins

theorem pBig_instrCases_hi3_mac {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 127 ≤ pc → pc < pBigBase + 134 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  obtain h := pBig_instrCases_mac hM ⟨hlo, hhi⟩ hins
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals (repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr))

theorem pBig_instrCases_hi3_fence {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 134 ≤ pc → pc < pBigBase + 135 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  obtain h := pBig_instrCases_fence hM ⟨hlo, hhi⟩ hins
  rcases h with ⟨rfl, rfl⟩
  all_goals (repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr))

theorem pBig_instrCases_hi3_lock {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 135 ≤ pc → pc < pBigBase + 137 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  obtain h := pBig_instrCases_lock hM ⟨hlo, hhi⟩ hins
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals (repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr))

theorem pBig_instrCases_hi3_mark {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 137 ≤ pc → pc < pBigBase + 139 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  obtain h := pBig_instrCases_mark hM ⟨hlo, hhi⟩ hins
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals (repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr))
/-- Every instruction of `p_big` from 139, by segment. -/

theorem pBig_instrCases_hi3 {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 127 ≤ pc → pc < pBigBase + 139 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  have hrange : (pBigBase + 127 ≤ pc ∧ pc < pBigBase + 134) ∨ (pBigBase + 134 ≤ pc ∧ pc < pBigBase + 135) ∨
    (pBigBase + 135 ≤ pc ∧ pc < pBigBase + 137) ∨ (pBigBase + 137 ≤ pc ∧ pc < pBigBase + 139) := by omega
  rcases hrange with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · exact pBig_instrCases_hi3_mac hM pc i hlo hhi hins
  · exact pBig_instrCases_hi3_fence hM pc i hlo hhi hins
  · exact pBig_instrCases_hi3_lock hM pc i hlo hhi hins
  · exact pBig_instrCases_hi3_mark hM pc i hlo hhi hins

theorem pBig_instrCases_hi4_assert {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 139 ≤ pc → pc < pBigBase + 141 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  obtain h := pBig_instrCases_assert hM ⟨hlo, hhi⟩ hins
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals (repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr))

theorem pBig_instrCases_hi4_switch {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 141 ≤ pc → pc < pBigBase + 143 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  obtain h := pBig_instrCases_switch hM ⟨hlo, hhi⟩ hins
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals (repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr))

theorem pBig_instrCases_hi4_auth {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 143 ≤ pc → pc < pBigBase + 147 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  obtain h := pBig_instrCases_auth hM ⟨hlo, hhi⟩ hins
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals (repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr))

theorem pBig_instrCases_hi4_tail {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 147 ≤ pc → pc < pBigBase + 148 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  obtain h := pBig_instrCases_tail hM ⟨hlo, hhi⟩ hins
  rcases h with ⟨rfl, rfl⟩
  all_goals (repeat (first | (apply Or.inl; refine ⟨?_, rfl⟩; rw [pBigBase_eq]; exact rfl) | apply Or.inr))

/-- Every instruction of `p_big` at a body address, by segment. -/

theorem pBig_instrCases_hi4 {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, pBigBase + 139 ≤ pc → pc < pBigBase + 148 → (M.code p_big).instr pc = some i →
    PBigInstr pc i := by
  intro pc i hlo hhi hins
  have hrange : (pBigBase + 139 ≤ pc ∧ pc < pBigBase + 141) ∨ (pBigBase + 141 ≤ pc ∧ pc < pBigBase + 143) ∨
    (pBigBase + 143 ≤ pc ∧ pc < pBigBase + 147) ∨ (pBigBase + 147 ≤ pc ∧ pc < pBigBase + 148) := by omega
  rcases hrange with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · exact pBig_instrCases_hi4_assert hM pc i hlo hhi hins
  · exact pBig_instrCases_hi4_switch hM pc i hlo hhi hins
  · exact pBig_instrCases_hi4_auth hM pc i hlo hhi hins
  · exact pBig_instrCases_hi4_tail hM pc i hlo hhi hins

theorem pBig_instrCases_of_elaborate {M : CodeModel} (hM : M.elaborate = elaborateText) :
    ∀ pc i, (M.code p_big).instr pc = some i → PBigInstr pc i := by
  intro pc i hins
  obtain ⟨hlo, hhi⟩ := pBig_instr_range hM hins
  by_cases h1 : pc < pBigBase + 29
  · exact pBig_instrCases_lo1 hM pc i (by omega) h1 hins
  by_cases h2 : pc < pBigBase + 52
  · exact pBig_instrCases_lo2 hM pc i (by omega) h2 hins
  by_cases h3 : pc < pBigBase + 69
  · exact pBig_instrCases_lo3 hM pc i (by omega) h3 hins
  by_cases h4 : pc < pBigBase + 86
  · exact pBig_instrCases_lo4 hM pc i (by omega) h4 hins
  by_cases h5 : pc < pBigBase + 107
  · exact pBig_instrCases_hi1 hM pc i (by omega) h5 hins
  by_cases h6 : pc < pBigBase + 127
  · exact pBig_instrCases_hi2 hM pc i (by omega) h6 hins
  by_cases h7 : pc < pBigBase + 139
  · exact pBig_instrCases_hi3 hM pc i (by omega) h7 hins
  · exact pBig_instrCases_hi4 hM pc i (by omega) (by omega) hins

/-- The facts bundle at `p_big` for a code model whose elaboration is the
    reference elaboration. -/
theorem pBigFacts_of_elaborate {M : CodeModel} (hM : M.elaborate = elaborateText) :
    PBigFacts M := by
  obtain ⟨ho, hq, hp, hr, hb, hm, hl, hrec, hcd, hf, hd, hs, -, hc, -, -, hdom, hdur, -⟩ :=
    pBig_declAt
  have hmac : ∃ pc r k d pu, (M.code p_big).instr pc = some (.mac r k d pu) := by
    have hs : pBigS[132]? = some (.mac (.num 6) (.num 1) (.num 2) 3) := by
      rw [pBigS_mac (show (5 : Nat) < 7 by omega)]
      simp only [pBigMacSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact ⟨pBigBase + 132, 6, 1, 2, 3, hh⟩
  have hct : ∃ pc r a b, (M.code p_big).instr pc = some (.ctEq r a b) := by
    have hs : pBigS[118]? = some (.ctEq (.num 6) (.num 1) (.num 4)) := by
      rw [pBigS_ctEq (show (11 : Nat) < 16 by omega)]
      simp only [pBigCtEqSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hh := pBig_instr_at hM hs
    simp only [elaborateStmt, elaborateOperand] at hh
    exact ⟨pBigBase + 118, 6, 1, 4, hh⟩
  have hblindEq : ((S.osCatalogue (osOfText p_big)).map fun c => c.io.blind).getD false =
      false := by
    rw [pBig_text.2.2.1]
    rfl
  have hblind : ¬ (((S.osCatalogue (osOfText p_big)).map fun c => c.io.blind).getD false =
      true) := by
    rw [hblindEq]
    exact Bool.false_ne_true
  have hfault : (M.decl p_big).faults = none := hf
  have hrowsEq : M.rowsOf p_big = [304, 5, 10, 12, 15, 7, 3, 18] := by
    simp only [CodeModel.rowsOf, pBig_text.2.1]
  have h3m : 3 ∈ M.rowsOf p_big := by
    rw [hrowsEq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))))))
  have h7m : 7 ∈ M.rowsOf p_big := by
    rw [hrowsEq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have h304m : 304 ∈ M.rowsOf p_big := by
    rw [hrowsEq]
    exact List.mem_cons_self
  refine ⟨pBig_code_eq hM, hM, fun c => pBig_entry hM c, pBig_instrCases_of_elaborate hM, ho, hq, hp,
    hr, hb, hm, hl, hrec, hcd, hd, hf, hs, hc, hdom, hdur, pBig_devices, ?_, ?_⟩
  · intro h hrows
    exact ⟨hrows.1 3 h3m, hrows.1 7 h7m⟩
  · intro h hrows
    have hbound : h.pageWords ≤ 2 ^ (304 / 32) := hrows.1 304 h304m
    obtain ⟨k, hk⟩ := hrows.2.1.2.1
    have h512 : 2 ^ (304 / 32) = 512 := rfl
    rw [h512] at hbound
    exact ⟨hbound, by have hpos : 0 < 2 ^ k := pow_pos (by omega) k; omega⟩

end Gabbro.Core.Goal.M1.BigB
