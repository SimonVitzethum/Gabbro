module
public import Core.Trusted.Proofs.K3.M1.PBig.Big4.RunsA
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common
public import Core.Trusted.Goal.Statement
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Row facts for `p_big`: the header selects catalogue row `304`, so the selected
  rows are that row and the automatic rows from its code features. `p_big`
  declares no outside party.
-/

/-- Every row `p_big` selects lies in the list the reference hardware satisfies,
    with row `304` for the page bound. -/
theorem pBig_rowsOf_subset {M : CodeModel} {i : Nat} (hi : i ∈ M.rowsOf p_big) :
    i ∈ ([304, 3, 5, 7, 10, 12, 15] : List Nat) := by
  unfold CodeModel.rowsOf at hi
  rw [pBig_text.2.1] at hi
  simp only [List.mem_append] at hi
  rcases hi with (((((hi | hi) | hi) | hi) | hi) | hi)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
    tauto
  · by_cases hc : (∃ pc r k d pu, (M.code p_big).instr pc = some (.mac r k d pu)) ∨
        (∃ pc k n pu al, (M.code p_big).instr pc = some (.crypto k n pu al)) ∨
        (∃ pc k d, (M.code p_big).instr pc = some (.wrap k d)) ∨
        (∃ pc k sz lb pu ly ex, (M.code p_big).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
        ∃ pc k st sz lb pu ly ex, (M.code p_big).instr pc = some (.allocS k st sz lb 1 pu ly ex)
    · rw [if_pos hc] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
      tauto
    · rw [if_neg hc] at hi
      cases hi
  · by_cases hc : ∃ pc r a b, (M.code p_big).instr pc = some (.ctEq r a b)
    · rw [if_pos hc] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
      tauto
    · rw [if_neg hc] at hi
      cases hi
  · by_cases hc : ((S.osCatalogue (osOfText p_big)).map fun c => c.io.blind).getD false = true
    · rw [if_pos hc] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
      tauto
    · rw [if_neg hc] at hi
      cases hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
    tauto
  · by_cases hc : (M.decl p_big).faults = none
    · rw [if_pos hc] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
      tauto
    · rw [if_neg hc] at hi
      cases hi

/-- A hardware choice satisfying the selected rows of `p_big`: the reference
    hardware of the named refuters, with page size `512`, within the page bound
    of row `304`. -/
theorem pBig_rowsHold_witness {M : CodeModel} :
    ∃ h, M.rowsHold p_big h ∧ h.faults = false ∧ h.cpuFaults = false ∧
      h.pageWords = 512 := by
  obtain ⟨h0, hplat0, hf0, hcf0, -, hb0, hpage0, -, -, -, -, -, -, -, -, -, hrows0⟩ :=
    RefNamed.refHwExists
  have hblind : ((S.osCatalogue (osOfText p_big)).map fun c => c.io.blind).getD false = false := by
    rw [pBig_text.2.2.1]
    rfl
  refine ⟨h0, ⟨?_, hplat0, hb0.trans hblind.symm⟩, hf0, hcf0, hpage0⟩
  intro i hi
  have hi' := pBig_rowsOf_subset hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi'
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show h0.pageWords ≤ 2 ^ (304 / 32)
    rw [hpage0]
  · exact hrows0 3 List.mem_cons_self
  · exact hrows0 5 (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact hrows0 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact hrows0 10 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  · exact hrows0 12 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  · exact hrows0 15 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))))

end Gabbro.Core.Goal.M1
