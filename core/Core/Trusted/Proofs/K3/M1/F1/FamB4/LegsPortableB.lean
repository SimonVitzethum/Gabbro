module

public import Core.Trusted.Proofs.K3.M1.F1.FamB4.PortableMainB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB

/-!
  The portability leg over B (LegsGoal:52-57, B part) at the five family programs, over an
  arbitrary model elaborating by `elaborateText` (assumption (E)). Only the equality of the
  crash flags and fault-freeness from the rows are used.
-/

/-- The portability leg over B at `p_det`. -/
theorem k3m1_pDet_portableB {M : CodeModel} (hE : M.elaborate = elaborateText) {h h' : Hw}
    (hrows : M.rowsHold p_det h) (_hrows' : M.rowsHold p_det h')
    (_hconf : h.confined = h'.confined) (_hhash : h.hash = h'.hash) (_hmac : h.mac = h'.mac)
    (_hkey : h.keyOf = h'.keyOf) (_hfaults : h.faults = h'.faults)
    (_hcpuEq : h.cpuFaults = h'.cpuFaults) (hcrashEq : h.crashes = h'.crashes)
    (_hpage : h.pageWords = h'.pageWords) (_hclock : Code.ClockFree (M.code p_det))
    (_hmca : h'.mca = true → h.mca = true) :
    ∀ x, M.execsB p_det h x → ∃ y, M.execsB p_det h' y ∧ SameThreads Ev.untimed x y := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, hlab⟩ := pDet_declF1
  exact f1_portableB (fun pc => pDet_instr hE pc) (fun pc i hi => pDet_instr_cases hE hi)
    (pDet_entry hE) ho (fun q => hlab q) hdomains hdurable
    (pDet_rowsHold_faultfree hE hrows).2 hcrashEq

/-- The portability leg over B at `p_fault`. -/
theorem k3m1_pFault_portableB {M : CodeModel} (hE : M.elaborate = elaborateText) {h h' : Hw}
    (hrows : M.rowsHold p_fault h) (_hrows' : M.rowsHold p_fault h')
    (_hconf : h.confined = h'.confined) (_hhash : h.hash = h'.hash) (_hmac : h.mac = h'.mac)
    (_hkey : h.keyOf = h'.keyOf) (_hfaults : h.faults = h'.faults)
    (_hcpuEq : h.cpuFaults = h'.cpuFaults) (hcrashEq : h.crashes = h'.crashes)
    (_hpage : h.pageWords = h'.pageWords) (_hclock : Code.ClockFree (M.code p_fault))
    (_hmca : h'.mca = true → h.mca = true) :
    ∀ x, M.execsB p_fault h x → ∃ y, M.execsB p_fault h' y ∧ SameThreads Ev.untimed x y := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, hlab⟩ := pFault_declF1
  exact f1_portableB (fun pc => pFault_instr hE pc) (fun pc i hi => pFault_instr_cases hE hi)
    (pFault_entry hE) ho (fun q => hlab q) hdomains hdurable
    (pFault_rowsHold_cpuFaults hE hrows) hcrashEq

/-- The portability leg over B at `p_share`. -/
theorem k3m1_pShare_portableB {M : CodeModel} (hE : M.elaborate = elaborateText) {h h' : Hw}
    (hrows : M.rowsHold p_share h) (_hrows' : M.rowsHold p_share h')
    (_hconf : h.confined = h'.confined) (_hhash : h.hash = h'.hash) (_hmac : h.mac = h'.mac)
    (_hkey : h.keyOf = h'.keyOf) (_hfaults : h.faults = h'.faults)
    (_hcpuEq : h.cpuFaults = h'.cpuFaults) (hcrashEq : h.crashes = h'.crashes)
    (_hpage : h.pageWords = h'.pageWords) (_hclock : Code.ClockFree (M.code p_share))
    (_hmca : h'.mca = true → h.mca = true) :
    ∀ x, M.execsB p_share h x → ∃ y, M.execsB p_share h' y ∧ SameThreads Ev.untimed x y := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, hlab⟩ := pShare_declF1
  exact f1_portableB (fun pc => pShare_instr hE pc) (fun pc i hi => pShare_instr_cases hE hi)
    (pShare_entry hE) ho (fun q => hlab q) hdomains hdurable
    (pShare_rowsHold_faultfree hE hrows).2 hcrashEq

/-- The portability leg over B at `p_secret`. -/
theorem k3m1_pSecret_portableB {M : CodeModel} (hE : M.elaborate = elaborateText) {h h' : Hw}
    (hrows : M.rowsHold p_secret h) (_hrows' : M.rowsHold p_secret h')
    (_hconf : h.confined = h'.confined) (_hhash : h.hash = h'.hash) (_hmac : h.mac = h'.mac)
    (_hkey : h.keyOf = h'.keyOf) (_hfaults : h.faults = h'.faults)
    (_hcpuEq : h.cpuFaults = h'.cpuFaults) (hcrashEq : h.crashes = h'.crashes)
    (_hpage : h.pageWords = h'.pageWords) (_hclock : Code.ClockFree (M.code p_secret))
    (_hmca : h'.mca = true → h.mca = true) :
    ∀ x, M.execsB p_secret h x → ∃ y, M.execsB p_secret h' y ∧ SameThreads Ev.untimed x y := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, hlab⟩ := pSecret_declF1
  exact f1_portableB (fun pc => pSecret_instr hE pc) (fun pc i hi => pSecret_instr_cases hE hi)
    (pSecret_entry hE) ho (fun q => hlab q) hdomains hdurable
    (pSecret_rowsHold_faultfree hE hrows).2 hcrashEq

/-- The portability leg over B at `p_blind`. -/
theorem k3m1_pBlind_portableB {M : CodeModel} (hE : M.elaborate = elaborateText) {h h' : Hw}
    (hrows : M.rowsHold p_blind h) (_hrows' : M.rowsHold p_blind h')
    (_hconf : h.confined = h'.confined) (_hhash : h.hash = h'.hash) (_hmac : h.mac = h'.mac)
    (_hkey : h.keyOf = h'.keyOf) (_hfaults : h.faults = h'.faults)
    (_hcpuEq : h.cpuFaults = h'.cpuFaults) (hcrashEq : h.crashes = h'.crashes)
    (_hpage : h.pageWords = h'.pageWords) (_hclock : Code.ClockFree (M.code p_blind))
    (_hmca : h'.mca = true → h.mca = true) :
    ∀ x, M.execsB p_blind h x → ∃ y, M.execsB p_blind h' y ∧ SameThreads Ev.untimed x y := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, hlab⟩ := pBlind_declF1
  exact f1_portableB (fun pc => pBlind_instr hE pc) (fun pc i hi => pBlind_instr_cases hE hi)
    (pBlind_entry hE) ho (fun q => hlab q) hdomains hdurable
    (pBlind_rowsHold_faultfree hE hrows).2 hcrashEq

end Gabbro.Core.Goal.M1.FamB4
