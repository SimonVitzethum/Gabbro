module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.ChainProgressB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-- Progress over machine B at a session text, in the exact form of
    `ProgressesB`. -/
theorem sessFam_progressesB {M : CodeModel} {txt : String} {base : Nat} (F : SessFacts M txt base)
    {hw : Hw} (hc : hw.cpuFaults = false) :
    ProgressesB (M.execsB txt hw) (M.code txt) hw
      (fun c => (M.decl txt).outside c || deviceCtx txt c) (deviceCtx txt) :=
  ⟨sess_progressesB_finite F hc, sess_progressesB_chain F hc⟩

/-- The progress leg over B at `p_sessA`. -/
theorem k3m1_sessA_progressesB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (_hr : M.rowsHold p_sessA h) (hc : h.cpuFaults = false) :
    ProgressesB (M.execsB p_sessA h) (M.code p_sessA) h
      (fun c => (M.decl p_sessA).outside c || deviceCtx p_sessA c) (deviceCtx p_sessA) :=
  sessFam_progressesB (sessFacts_p_sessA hE) hc

/-- The progress leg over B at `p_sessB`. -/
theorem k3m1_sessB_progressesB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (_hr : M.rowsHold p_sessB h) (hc : h.cpuFaults = false) :
    ProgressesB (M.execsB p_sessB h) (M.code p_sessB) h
      (fun c => (M.decl p_sessB).outside c || deviceCtx p_sessB c) (deviceCtx p_sessB) :=
  sessFam_progressesB (sessFacts_p_sessB hE) hc

end Gabbro.Core.Goal.M1.Session
