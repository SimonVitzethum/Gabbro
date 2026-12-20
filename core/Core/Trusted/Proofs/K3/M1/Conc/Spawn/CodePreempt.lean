module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.Code

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The remaining elaborated facts of `p_preempt` (assignment K3-W6): its instruction cases,
  entries, code and selected rows, factored out of `Code` for the file size limit.
-/

theorem pPreempt_instr_cases : ∀ pc i, (elaborateText p_preempt).instr pc = some i →
    (pc = 4 ∧ i = .const 0 2) ∨ (pc = 5 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = 6 ∧ i = .spawn 0 0) ∨ (pc = 7 ∧ i = .preempt 0) ∨
    (pc = 8 ∧ i = .const 0 0) ∨ (pc = 9 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = 10 ∧ i = .stop) ∨ (pc = 11 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = 12 ∧ i = .jump 11) := by
  intro pc i hi
  rw [pPreempt_instr] at hi
  by_cases h4 : pc = 4
  · subst h4
    simp only [↓reduceIte, Option.some.injEq] at hi
    exact Or.inl ⟨rfl, hi.symm⟩
  · by_cases h5 : pc = 5
    · subst h5
      simp only [h4, ↓reduceIte, Option.some.injEq] at hi
      exact Or.inr (Or.inl ⟨rfl, hi.symm⟩)
    · by_cases h6 : pc = 6
      · subst h6
        simp only [h4, h5, ↓reduceIte, Option.some.injEq] at hi
        exact Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))
      · by_cases h7 : pc = 7
        · subst h7
          simp only [h4, h5, h6, ↓reduceIte, Option.some.injEq] at hi
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))
        · by_cases h8 : pc = 8
          · subst h8
            simp only [h4, h5, h6, h7, ↓reduceIte, Option.some.injEq] at hi
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))))
          · by_cases h9 : pc = 9
            · subst h9
              simp only [h4, h5, h6, h7, h8, ↓reduceIte, Option.some.injEq] at hi
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))))
            · by_cases h10 : pc = 10
              · subst h10
                simp only [h4, h5, h6, h7, h8, h9, ↓reduceIte, Option.some.injEq] at hi
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))))))
              · by_cases h11 : pc = 11
                · subst h11
                  simp only [h4, h5, h6, h7, h8, h9, h10, ↓reduceIte, Option.some.injEq] at hi
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))))))
                · by_cases h12 : pc = 12
                  · subst h12
                    simp only [h4, h5, h6, h7, h8, h9, h10, h11, ↓reduceIte,
                      Option.some.injEq] at hi
                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      ⟨rfl, hi.symm⟩)))))))
                  · simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12, ↓reduceIte] at hi
                    cases hi


theorem pPreempt_entry_all : ∀ c, (elaborateText p_preempt).entry c =
    if c = 2 then 11 else 4 := by
  intro c
  by_cases hc : c = 2
  · subst hc
    simp only [↓reduceIte]
    exact pPreempt_entry
  · have h := entry_printTextOf_default pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne c (by
        show List.find? (fun e : Ctx × Nat => e.1 == c) [(2, 11)] = none
        have hbeq : ¬ ((2 : Ctx) == c) = true := by
          simp only [beq_iff_eq]
          exact fun h => hc h.symm
        simp only [List.find?_cons, hbeq, ↓reduceIte, List.find?_nil])
    simp only [hc, ↓reduceIte]
    show (elaborateText (printTextOf pPreemptD pPreemptS)).entry c = 4
    exact h


theorem pPreempt_code_of {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.code p_preempt = elaborateText p_preempt := by
  simp only [CodeModel.code, hE, pPreempt_devices, Gabbro.Core.LibAB.withDevices]


theorem pPreempt_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_preempt = [7, 3, 18, 29] := by
  have hcode : M.code p_preempt = elaborateText p_preempt := pPreempt_code_of hE
  have hmac : ¬ ((∃ pc r k d pu, (M.code p_preempt).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p_preempt).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p_preempt).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p_preempt).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p_preempt).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      rw [hcode] at hpc <;>
      (obtain (⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ |
        ⟨-, h⟩) := pPreempt_instr_cases pc _ hpc <;> cases h)
  have hct : ¬ ∃ pc r a b, (M.code p_preempt).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    rw [hcode] at hpc
    obtain (⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ |
      ⟨-, h⟩) := pPreempt_instr_cases pc _ hpc <;> cases h
  have hblind : ¬ ((S.osCatalogue (osOfText p_preempt)).map fun c => c.io.blind).getD false =
      true := by
    rw [pPreempt_text.2.2.1]
    simp only [S.osCatalogue, S.genericContract]
    exact Bool.false_ne_true
  have hf : (M.decl p_preempt).faults = none := pPreempt_declAt.2.2.2.2.2.2.2.2.2.2.1
  simp only [CodeModel.rowsOf, pPreempt_text.2.1, if_neg hmac, if_neg hct, if_neg hblind,
    if_pos hf, List.append_nil, List.cons_append, List.nil_append]


theorem pPreempt_rowsHold_faultfree {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hr : M.rowsHold p_preempt h) : h.faults = false ∧ h.cpuFaults = false := by
  have h7 : (catalogue 7).holds h :=
    hr.1 7 (by rw [pPreempt_rowsOf hE]; exact List.mem_cons_self)
  have h3 : (catalogue 3).holds h :=
    hr.1 3 (by rw [pPreempt_rowsOf hE]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨h3, h7⟩

end Gabbro.Core.Goal.M1
