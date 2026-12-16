module
public import Core.Trusted.Proofs.K3.M1.Big4.RunsA
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common
public import Core.Trusted.Goal.Statement
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Row facts for `p_big` after the header repair (assignment K3-W3, step 0 of r4):
  the header declares context `1` outside and selects catalogue row `16`, so the
  selected rows are those of the text (`16`) and the automatic rows from its code
  features. The earlier one-step counter to the A-guarantees leg (an unconfined
  outside access from the start state) no longer satisfies the selected rows and
  is deleted.

  Remaining defect, stated here without a formal counter run: the grant segment
  hands context `1` a live `512`-word cell. On hardware with `pageWords = 1024`
  (which satisfies row `16` and `PlatformOk`) and with the allocator choosing
  base `1` for that cell, a confined outside write at word `0` is legal
  (`OnPages` holds, the layout clause is vacuous below the base) but lies outside
  the cell, so `MemorySafe` fails. No fixed cell size fills its pages for every
  power-of-two page size, so aligning the allocation cannot repair this; the
  A- and B-guarantees legs for `p_big` need a model-level decision, not a
  program alignment. The share segment ends its cell by revocation (see
  `pBigShareSeg`), so the corresponding freed-cell-after-share defect is gone.
-/

/-- Every row `p_big` selects lies in the list the reference hardware satisfies,
    with row `32` for the confinement of context `1` and row `304` for the page bound. -/
theorem pBig_rowsOf_subset {M : CodeModel} {i : Nat} (hi : i ∈ M.rowsOf p_big) :
    i ∈ ([32, 304, 3, 5, 7, 10, 12, 15] : List Nat) := by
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
    hardware of the named refuters, with context `1` confined (row `32`) and
    page size `512`, within the page bound of row `304`. -/
theorem pBig_rowsHold_witness {M : CodeModel} :
    ∃ h, M.rowsHold p_big h ∧ h.faults = false ∧ h.cpuFaults = false ∧
      h.confined 1 = true ∧ h.pageWords = 512 := by
  obtain ⟨h0, hplat0, hf0, hcf0, -, hb0, hpage0, -, -, -, -, -, -, -, -, -, hrows0⟩ :=
    RefNamed.refHwExists
  set h : Hw := { h0 with confined := fun c => decide (c = 1) } with hhdef
  have hplat : h.PlatformOk := by
    obtain ⟨hc, hpage, hdur, hwall0, hwall, hdma, hflush0, hpersist⟩ := hplat0
    exact ⟨hc, hpage, hdur, hwall0, hwall, hdma, hflush0, hpersist⟩
  have hblind : ((S.osCatalogue (osOfText p_big)).map fun c => c.io.blind).getD false = false := by
    rw [pBig_text.2.2.1]
    rfl
  have hflush : h.iommuFlushOnRevoke = true := hplat.2.2.2.2.2.2.1
  refine ⟨h, ⟨?_, hplat, hb0.trans hblind.symm⟩, hf0, hcf0, rfl, hpage0⟩
  intro i hi
  have hi' := pBig_rowsOf_subset hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi'
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show h.confined (32 / 32) = true ∧ h.pageWords ≠ 0 ∧ h.iommuFlushOnRevoke = true
    exact ⟨rfl, by rw [hpage0]; omega, hflush⟩
  · show h.pageWords ≤ 2 ^ (304 / 32)
    rw [hpage0]
    decide
  · exact hrows0 3 List.mem_cons_self
  · exact hrows0 5 (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact hrows0 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact hrows0 10 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  · exact hrows0 12 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  · exact hrows0 15 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))))

end Gabbro.Core.Goal.M1
