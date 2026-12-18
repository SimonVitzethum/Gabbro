module

public import Core.Trusted.Proofs.K3.M1.F1.FamB6.RefBMainF1B
public import Core.Trusted.Proofs.K3.M1.F1.FamB.LegsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB6

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB

/-!
  The `RefinesIdeal` leg over B (LegsGoal:39-40, second conjunct) at the five family
  programs, over an arbitrary model elaborating by `elaborateText` (assumption (E)),
  in the exact form of the goal conjunct. At `p_fault` the fault events of an
  execution are environment steps: shown, but with `visible = false` and
  `error = true`, so inside a unit they are admitted error steps that form no
  counted visible step, and at phase `p0` they are plain environment steps; the
  leg therefore holds there as at the other programs, with no counterexample.
  -/

/-- The `RefinesIdeal` leg over B at `p_det`. -/
theorem k3m1_pDet_refinesIdealB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_det h) :
    IdealRun.RefinesIdeal (implB (M.code p_det) (fun x => ∃ w, M.execsB p_det
      {h with isolated := fun _ => false, wall := w} x) (M.decl p_det).outside
      (durableOfText p_det)) [] := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, hlab⟩ := pDet_declF1
  exact f1_refinesIdealB (fun pc i hi => pDet_instr_cases hE hi) (pDet_entry hE) ho
    (fun q => hlab q) hdurable (pDet_rowsHold_faultfree hE hrows).2

/-- The `RefinesIdeal` leg over B at `p_fault`. -/
theorem k3m1_pFault_refinesIdealB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_fault h) :
    IdealRun.RefinesIdeal (implB (M.code p_fault) (fun x => ∃ w, M.execsB p_fault
      {h with isolated := fun _ => false, wall := w} x) (M.decl p_fault).outside
      (durableOfText p_fault)) [] := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, hlab⟩ := pFault_declF1
  exact f1_refinesIdealB (fun pc i hi => pFault_instr_cases hE hi) (pFault_entry hE) ho
    (fun q => hlab q) hdurable (pFault_rowsHold_cpuFaults hE hrows)

/-- The `RefinesIdeal` leg over B at `p_share`. -/
theorem k3m1_pShare_refinesIdealB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_share h) :
    IdealRun.RefinesIdeal (implB (M.code p_share) (fun x => ∃ w, M.execsB p_share
      {h with isolated := fun _ => false, wall := w} x) (M.decl p_share).outside
      (durableOfText p_share)) [] := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, hlab⟩ := pShare_declF1
  exact f1_refinesIdealB (fun pc i hi => pShare_instr_cases hE hi) (pShare_entry hE) ho
    (fun q => hlab q) hdurable (pShare_rowsHold_faultfree hE hrows).2

/-- The `RefinesIdeal` leg over B at `p_secret`. -/
theorem k3m1_pSecret_refinesIdealB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_secret h) :
    IdealRun.RefinesIdeal (implB (M.code p_secret) (fun x => ∃ w, M.execsB p_secret
      {h with isolated := fun _ => false, wall := w} x) (M.decl p_secret).outside
      (durableOfText p_secret)) [] := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, hlab⟩ := pSecret_declF1
  exact f1_refinesIdealB (fun pc i hi => pSecret_instr_cases hE hi) (pSecret_entry hE) ho
    (fun q => hlab q) hdurable (pSecret_rowsHold_faultfree hE hrows).2

/-- The `RefinesIdeal` leg over B at `p_blind`. -/
theorem k3m1_pBlind_refinesIdealB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_blind h) :
    IdealRun.RefinesIdeal (implB (M.code p_blind) (fun x => ∃ w, M.execsB p_blind
      {h with isolated := fun _ => false, wall := w} x) (M.decl p_blind).outside
      (durableOfText p_blind)) [] := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, hlab⟩ := pBlind_declF1
  exact f1_refinesIdealB (fun pc i hi => pBlind_instr_cases hE hi) (pBlind_entry hE) ho
    (fun q => hlab q) hdurable (pBlind_rowsHold_faultfree hE hrows).2

end Gabbro.Core.Goal.M1.FamB6
