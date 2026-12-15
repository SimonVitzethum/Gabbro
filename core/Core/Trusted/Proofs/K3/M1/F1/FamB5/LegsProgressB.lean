module

public import Core.Trusted.Proofs.K3.M1.F1.FamB5.ChainF1B
public import Core.Trusted.Proofs.K3.M1.F1.FamB.LegsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB

/-!
  The progress leg over B (LegsGoal:46-48) at the five family programs, over an
  arbitrary model elaborating by `elaborateText` (assumption (E)), in the exact form
  of the goal conjunct. Fairness enters only as the premise of the chain conjunct of
  `ProgressesB` itself; the finite part needs no fairness.
  -/

/-- The progress leg over B at `p_det`. -/
theorem k3m1_pDet_progressesB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_det h) (hcpu : h.cpuFaults = false) :
    ProgressesB (M.execsB p_det h) (M.code p_det) h
      (fun c => (M.decl p_det).outside c || deviceCtx p_det c) (deviceCtx p_det) := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, hlab⟩ := pDet_declF1
  exact f1_progressesB (fun pc => pDet_instr hE pc) (fun pc i hi => pDet_instr_cases hE hi)
    (pDet_entry hE) ho (fun q => hlab q) (hdomains 0) hdurable hcpu

/-- The progress leg over B at `p_fault`. -/
theorem k3m1_pFault_progressesB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_fault h) (hcpu : h.cpuFaults = false) :
    ProgressesB (M.execsB p_fault h) (M.code p_fault) h
      (fun c => (M.decl p_fault).outside c || deviceCtx p_fault c) (deviceCtx p_fault) := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, hlab⟩ := pFault_declF1
  exact f1_progressesB (fun pc => pFault_instr hE pc) (fun pc i hi => pFault_instr_cases hE hi)
    (pFault_entry hE) ho (fun q => hlab q) (hdomains 0) hdurable hcpu

/-- The progress leg over B at `p_share`. -/
theorem k3m1_pShare_progressesB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_share h) (hcpu : h.cpuFaults = false) :
    ProgressesB (M.execsB p_share h) (M.code p_share) h
      (fun c => (M.decl p_share).outside c || deviceCtx p_share c) (deviceCtx p_share) := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, hlab⟩ := pShare_declF1
  exact f1_progressesB (fun pc => pShare_instr hE pc) (fun pc i hi => pShare_instr_cases hE hi)
    (pShare_entry hE) ho (fun q => hlab q) (hdomains 0) hdurable hcpu

/-- The progress leg over B at `p_secret`. -/
theorem k3m1_pSecret_progressesB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_secret h) (hcpu : h.cpuFaults = false) :
    ProgressesB (M.execsB p_secret h) (M.code p_secret) h
      (fun c => (M.decl p_secret).outside c || deviceCtx p_secret c) (deviceCtx p_secret) := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, hlab⟩ := pSecret_declF1
  exact f1_progressesB (fun pc => pSecret_instr hE pc)
    (fun pc i hi => pSecret_instr_cases hE hi) (pSecret_entry hE) ho (fun q => hlab q)
    (hdomains 0) hdurable hcpu

/-- The progress leg over B at `p_blind`. -/
theorem k3m1_pBlind_progressesB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_blind h) (hcpu : h.cpuFaults = false) :
    ProgressesB (M.execsB p_blind h) (M.code p_blind) h
      (fun c => (M.decl p_blind).outside c || deviceCtx p_blind c) (deviceCtx p_blind) := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, hlab⟩ := pBlind_declF1
  exact f1_progressesB (fun pc => pBlind_instr hE pc) (fun pc i hi => pBlind_instr_cases hE hi)
    (pBlind_entry hE) ho (fun q => hlab q) (hdomains 0) hdurable hcpu

end Gabbro.Core.Goal.M1.FamB5
