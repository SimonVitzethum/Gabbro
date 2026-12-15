module

public import Core.Trusted.Proofs.K3.M1.F1.FamB4.SCSimB
public import Core.Trusted.Proofs.K3.M1.F1.FamB.LegsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB

/-!
  The SC leg (LegsGoal:49-51) at the five family programs, over an arbitrary model elaborating
  by `elaborateText` (assumption (E)). The `ScOnly` and `ClockFree` hypotheses of the goal
  conjunct are not needed for the replay.
-/

/-- The SC leg at `p_det`. -/
theorem k3m1_pDet_sc {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_det h) (_hsc : Code.ScOnly (M.code p_det))
    (_hclock : Code.ClockFree (M.code p_det)) :
    ∀ x, M.execsB p_det h x →
      (x.NoOutsideWrites (M.decl p_det).outside ∨ h.mca = true) →
      ∃ y, M.execsA p_det h y ∧ SameThreadsComm x y := by
  obtain ⟨ho, -, -, hq, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, hlab⟩ := pDet_declF1
  exact f1_sc (fun pc => pDet_instr hE pc) (fun pc i hi => pDet_instr_cases hE hi)
    (pDet_entry hE) ho (fun q => hq q) (fun q => hlab q) hdomains hdurable
    (pDet_rowsHold_faultfree hE hrows).2

/-- The SC leg at `p_fault`. -/
theorem k3m1_pFault_sc {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_fault h) (_hsc : Code.ScOnly (M.code p_fault))
    (_hclock : Code.ClockFree (M.code p_fault)) :
    ∀ x, M.execsB p_fault h x →
      (x.NoOutsideWrites (M.decl p_fault).outside ∨ h.mca = true) →
      ∃ y, M.execsA p_fault h y ∧ SameThreadsComm x y := by
  obtain ⟨ho, -, -, hq, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, hlab⟩ := pFault_declF1
  exact f1_sc (fun pc => pFault_instr hE pc) (fun pc i hi => pFault_instr_cases hE hi)
    (pFault_entry hE) ho (fun q => hq q) (fun q => hlab q) hdomains hdurable
    (pFault_rowsHold_cpuFaults hE hrows)

/-- The SC leg at `p_share`. -/
theorem k3m1_pShare_sc {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_share h) (_hsc : Code.ScOnly (M.code p_share))
    (_hclock : Code.ClockFree (M.code p_share)) :
    ∀ x, M.execsB p_share h x →
      (x.NoOutsideWrites (M.decl p_share).outside ∨ h.mca = true) →
      ∃ y, M.execsA p_share h y ∧ SameThreadsComm x y := by
  obtain ⟨ho, -, -, hq, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, hlab⟩ := pShare_declF1
  exact f1_sc (fun pc => pShare_instr hE pc) (fun pc i hi => pShare_instr_cases hE hi)
    (pShare_entry hE) ho (fun q => hq q) (fun q => hlab q) hdomains hdurable
    (pShare_rowsHold_faultfree hE hrows).2

/-- The SC leg at `p_secret`. -/
theorem k3m1_pSecret_sc {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_secret h) (_hsc : Code.ScOnly (M.code p_secret))
    (_hclock : Code.ClockFree (M.code p_secret)) :
    ∀ x, M.execsB p_secret h x →
      (x.NoOutsideWrites (M.decl p_secret).outside ∨ h.mca = true) →
      ∃ y, M.execsA p_secret h y ∧ SameThreadsComm x y := by
  obtain ⟨ho, -, -, hq, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, hlab⟩ := pSecret_declF1
  exact f1_sc (fun pc => pSecret_instr hE pc) (fun pc i hi => pSecret_instr_cases hE hi)
    (pSecret_entry hE) ho (fun q => hq q) (fun q => hlab q) hdomains hdurable
    (pSecret_rowsHold_faultfree hE hrows).2

/-- The SC leg at `p_blind`. -/
theorem k3m1_pBlind_sc {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_blind h) (_hsc : Code.ScOnly (M.code p_blind))
    (_hclock : Code.ClockFree (M.code p_blind)) :
    ∀ x, M.execsB p_blind h x →
      (x.NoOutsideWrites (M.decl p_blind).outside ∨ h.mca = true) →
      ∃ y, M.execsA p_blind h y ∧ SameThreadsComm x y := by
  obtain ⟨ho, -, -, hq, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, hlab⟩ := pBlind_declF1
  exact f1_sc (fun pc => pBlind_instr hE pc) (fun pc i hi => pBlind_instr_cases hE hi)
    (pBlind_entry hE) ho (fun q => hq q) (fun q => hlab q) hdomains hdurable
    (pBlind_rowsHold_faultfree hE hrows).2

end Gabbro.Core.Goal.M1.FamB4
