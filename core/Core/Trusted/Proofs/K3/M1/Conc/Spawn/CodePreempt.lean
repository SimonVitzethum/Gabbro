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
    (pc = pPreemptD.length ∧ i = .const 0 2) ∨ (pc = pPreemptD.length + 1 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = pPreemptD.length + 2 ∧ i = .spawn 0 0) ∨ (pc = pPreemptD.length + 3 ∧ i = .preempt 0) ∨
    (pc = pPreemptD.length + 4 ∧ i = .const 0 0) ∨ (pc = pPreemptD.length + 5 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = pPreemptD.length + 6 ∧ i = .stop) ∨ (pc = pPreemptD.length + 7 ∧ i = .send 0 0 0 0 false none) ∨
    (pc = pPreemptD.length + 8 ∧ i = .jump (pPreemptD.length + 7)) := by
  intro pc i hi
  rw [pPreempt_instr] at hi
  by_cases h4 : pc = pPreemptD.length
  · subst h4
    simp only [↓reduceIte, Option.some.injEq] at hi
    exact Or.inl ⟨rfl, hi.symm⟩
  · by_cases h5 : pc = pPreemptD.length + 1
    · subst h5
      simp only [h4, ↓reduceIte, Option.some.injEq] at hi
      exact Or.inr (Or.inl ⟨rfl, hi.symm⟩)
    · by_cases h6 : pc = pPreemptD.length + 2
      · subst h6
        simp only [h4, h5, ↓reduceIte, Option.some.injEq] at hi
        exact Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))
      · by_cases h7 : pc = pPreemptD.length + 3
        · subst h7
          simp only [h4, h5, h6, ↓reduceIte, Option.some.injEq] at hi
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))
        · by_cases h8 : pc = pPreemptD.length + 4
          · subst h8
            simp only [h4, h5, h6, h7, ↓reduceIte, Option.some.injEq] at hi
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))))
          · by_cases h9 : pc = pPreemptD.length + 5
            · subst h9
              simp only [h4, h5, h6, h7, h8, ↓reduceIte, Option.some.injEq] at hi
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))))
            · by_cases h10 : pc = pPreemptD.length + 6
              · subst h10
                simp only [h4, h5, h6, h7, h8, h9, ↓reduceIte, Option.some.injEq] at hi
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))))))
              · by_cases h11 : pc = pPreemptD.length + 7
                · subst h11
                  simp only [h4, h5, h6, h7, h8, h9, h10, ↓reduceIte, Option.some.injEq] at hi
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))))))
                · by_cases h12 : pc = pPreemptD.length + 8
                  · subst h12
                    simp only [h4, h5, h6, h7, h8, h9, h10, h11, ↓reduceIte,
                      Option.some.injEq] at hi
                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                      ⟨rfl, hi.symm⟩)))))))
                  · simp only [h4, h5, h6, h7, h8, h9, h10, h11, h12, ↓reduceIte] at hi
                    cases hi


theorem pPreempt_entry_all : ∀ c, (elaborateText p_preempt).entry c =
    if c = 2 then pPreemptD.length + 7 else pPreemptD.length := by
  intro c
  by_cases hc : c = 2
  · subst hc
    simp only [↓reduceIte]
    exact pPreempt_entry
  · have h := entry_printTextOf_default pPreempt_declPrintable pPreempt_textOk
      pPreempt_ne c (by
        show List.find? (fun e : Ctx × Nat => e.1 == c) [(2, pPreemptD.length + 7)] = none
        have hbeq : ¬ ((2 : Ctx) == c) = true := by
          simp only [beq_iff_eq]
          exact fun h => hc h.symm
        simp only [List.find?_cons, hbeq, ↓reduceIte, List.find?_nil])
    simp only [hc, ↓reduceIte]
    show (elaborateText (printTextOf pPreemptD pPreemptS)).entry c = pPreemptD.length
    exact h


theorem pPreempt_code_of {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.code p_preempt = elaborateText p_preempt := by
  simp only [CodeModel.code, hE, pPreempt_devices, Gabbro.Core.LibAB.withDevices]


theorem pPreempt_rowsOf {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.rowsOf p_preempt = [7, 3, 18, 19, 24, 25, 26, 27] := by
  simp only [CodeModel.rowsOf, pPreempt_text.2.1]


theorem pPreempt_rowsHold_faultfree {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hr : M.rowsHold p_preempt h) : h.faults = false ∧ h.cpuFaults = false := by
  have h7 : (catalogue 7).holds h :=
    hr.1 7 (by rw [pPreempt_rowsOf hE]; exact List.mem_cons_self)
  have h3 : (catalogue 3).holds h :=
    hr.1 3 (by rw [pPreempt_rowsOf hE]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨h3, h7⟩

end Gabbro.Core.Goal.M1
