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
    i ∈ ([304, 3, 5, 7, 10, 12, 15, 18, 23] : List Nat) := by
  unfold CodeModel.rowsOf at hi
  rw [pBig_text.2.1] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
  tauto
/-- A hardware choice satisfying the selected rows of `p_big`: the reference
    hardware of the named refuters, with page size `512`, within the page bound
    of row `304`. -/
theorem pBig_rowsHold_witness {M : CodeModel} :
    ∃ h, M.rowsHold p_big h ∧ h.faults = false ∧ h.cpuFaults = false ∧
      h.pageWords = 512 := by
  obtain ⟨h0, hh0⟩ := Hw.CryptoOk_erfuellbar
  set h : Hw := { h0 with
    pageWords := 512, dur := fun _ _ _ => 1, touch := fun _ _ _ => 0,
    wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, storeBypass := false,
    bufferSampling := false, specBarrier := true, specFollowsCode := true,
    cpuFaults := false, faults := false, crashes := false, dmaCoherent := true,
    iommuFlushOnRevoke := true, persistAtomic8 := true, blindHost := false,
    timingCell := fun _ => 0, specWindow := 0, imageIntact := true } with hhdef
  have hplat : h.PlatformOk := by
    refine ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one, rfl, ?_⟩
    intro tl x
    show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
    rw [List.foldl_append]
    exact Nat.le_refl _
  refine ⟨h, ⟨?_, hplat, ?_⟩, rfl, rfl, rfl⟩
  · intro i hi
    have hi' := pBig_rowsOf_subset hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi'
    rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show h.pageWords ≤ 2 ^ (304 / 32)
      rw [show h.pageWords = 512 from rfl]
    · exact rfl
    · refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, rfl⟩
    · exact rfl
    · exact rfl
    · exact rfl
    · exact rfl
    · exact rfl
    · exact hh0
  · rw [pBig_text.2.2.1]
    rfl

end Gabbro.Core.Goal.M1
