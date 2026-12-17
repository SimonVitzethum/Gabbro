module

public import Core.Trusted.Proofs.K3.M1.PBig.Big4.AGuaranteesCounter

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Hardware witness for the occurrence theorems at `p_big` (assignment K3-NV): the
  rows witness of `pBig_rowsHold_witness`, with a speculation window of `4`, crashes
  enabled and the outside touching every timing cell. None of the selected rows
  speaks of those three fields, so the rows still hold.
-/

/-- A hardware choice satisfying the selected rows of `p_big`, fault-free, with
    page size `512`, a speculation window of `4`, crashes enabled and the outside
    touching every timing cell. -/
theorem pBig_hw_witness {M : CodeModel} :
    ∃ h, M.rowsHold p_big h ∧ h.faults = false ∧ h.cpuFaults = false ∧
      h.pageWords = 512 ∧ h.specWindow = 4 ∧ h.crashes = true ∧
      (∀ c, h.outsideTouches c = true) := by
  obtain ⟨h0, hrows0, hf0, hc0, -, hpw0⟩ := pBig_rowsHold_witness (M := M)
  refine ⟨{ h0 with specWindow := 4, crashes := true, outsideTouches := fun _ => true },
    ⟨?_, ?_, ?_⟩, hf0, hc0, hpw0, rfl, rfl, fun _ => rfl⟩
  · intro i hi
    have hi2 := pBig_rowsOf_subset hi
    have hh := hrows0.1 i hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi2
    rcases hi2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hh
  · obtain ⟨hcrypto, hpage, hdur, hwall0, hwall, hdma, hflush, hpersist⟩ := hrows0.2.1
    exact ⟨hcrypto, hpage, hdur, hwall0, hwall, hdma, hflush, hpersist⟩
  · exact hrows0.2.2

end Gabbro.Core.Goal.M1
