module

public import Core.Trusted.Proofs.K3.M1.F1.FamB.SecureB
public import Core.Trusted.Proofs.K3.M1.F1.FamB.ProbB
public import Core.Trusted.Proofs.K3.M1.F1.FamB.GuaranteesB
public import Core.Trusted.Proofs.K3.M1.F1.FamB.BridgeB
public import Core.Trusted.Proofs.K3.M1.F1.FamB.RefinesAPos
public import Core.Trusted.Proofs.K3.M1.F1.FamB.PartnerSecureB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The B legs of `GabbroGoal` (Goal/LegsGoal.lean:31-37, 60-62, and the vacuous part of
  58-59) at the five family programs, over an arbitrary model elaborating by
  `elaborateText` (assumption (E) of the K3.2/K3.3 frame; no site-map assumption is
  needed). At `p_blind` the send carries label `1` on channel `1`, so `NoDownFlow`
  (`Flows 1 1`) holds. The `Secure` leg at `p_secret` does not go by the identity
  pairing at level `0` (its answers to question `0` carry label `1`); it is proved by
  the zeroed partner (`PartnerSecureB.f1_secureB_zero`).
-/

/-- The `BGuarantees` leg (LegsGoal:31-32) at `p_det`. -/
theorem k3m1_pDet_bGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (_hrows : M.rowsHold p_det h) (_hf : h.faults = false) (hc : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p_det h x) : M.BGuarantees p_det h x := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, hproto, -, hreach, -, hbudget, hmem, hhold, -,
    hrecover, -, -, -, hdurable, -, hlab⟩ := pDet_declF1
  exact f1_bGuarantees (fun pc i hi => pDet_instr_cases hE hi) (pDet_entry hE) ho (fun q => hlab q) hproto hreach
    hbudget hmem hhold hrecover hdurable rfl hc hx

/-- The `BGuarantees` leg (LegsGoal:31-32) at `p_fault`. -/
theorem k3m1_pFault_bGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (_hrows : M.rowsHold p_fault h) (_hf : h.faults = false) (hc : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p_fault h x) : M.BGuarantees p_fault h x := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, hproto, -, hreach, -, hbudget, hmem, hhold, -,
    hrecover, -, -, -, hdurable, -, hlab⟩ := pFault_declF1
  exact f1_bGuarantees (fun pc i hi => pFault_instr_cases hE hi) (pFault_entry hE) ho (fun q => hlab q) hproto
    hreach hbudget hmem hhold hrecover hdurable rfl hc hx

/-- The `BGuarantees` leg (LegsGoal:31-32) at `p_share`. -/
theorem k3m1_pShare_bGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (_hrows : M.rowsHold p_share h) (_hf : h.faults = false) (hc : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p_share h x) : M.BGuarantees p_share h x := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, hproto, -, hreach, -, hbudget, hmem, hhold, -,
    hrecover, -, -, -, hdurable, -, hlab⟩ := pShare_declF1
  exact f1_bGuarantees (fun pc i hi => pShare_instr_cases hE hi) (pShare_entry hE) ho (fun q => hlab q) hproto
    hreach hbudget hmem hhold hrecover hdurable rfl hc hx

/-- The `BGuarantees` leg (LegsGoal:31-32) at `p_secret`. -/
theorem k3m1_pSecret_bGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (_hrows : M.rowsHold p_secret h) (_hf : h.faults = false) (hc : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p_secret h x) : M.BGuarantees p_secret h x := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, hproto, -, hreach, -, hbudget, hmem, hhold, -,
    hrecover, -, -, -, hdurable, -, hlab⟩ := pSecret_declF1
  exact f1_bGuarantees (fun pc i hi => pSecret_instr_cases hE hi) (pSecret_entry hE) ho (fun q => hlab q) hproto
    hreach hbudget hmem hhold hrecover hdurable rfl hc hx

/-- The `BGuarantees` leg (LegsGoal:31-32) at `p_blind`: label `1` flows to channel `1`. -/
theorem k3m1_pBlind_bGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (_hrows : M.rowsHold p_blind h) (_hf : h.faults = false) (hc : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p_blind h x) : M.BGuarantees p_blind h x := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, hproto, -, hreach, -, hbudget, hmem, hhold, -,
    hrecover, -, -, -, hdurable, -, hlab⟩ := pBlind_declF1
  exact f1_bGuarantees (fun pc i hi => pBlind_instr_cases hE hi) (pBlind_entry hE) ho (fun q => hlab q) hproto hreach
    hbudget hmem hhold hrecover hdurable rfl hc hx

/-- The `Secure` leg over B (LegsGoal:34-35, B part) at `p_det`. -/
theorem k3m1_pDet_secureB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (_hrows : M.rowsHold p_det h) (_hf : h.faults = false) (hc : h.cpuFaults = false) (ℓ : Nat) :
    M.Secure p_det h ℓ (M.execsB p_det h) := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlab⟩ :=
    pDet_declF1
  exact f1_secureB (fun pc i hi => pDet_instr_cases hE hi) (pDet_entry hE) ho (fun q => hlab q) hc
    (fun _ => Nat.zero_and ℓ)

/-- The `Secure` leg over B (LegsGoal:34-35, B part) at `p_fault`. -/
theorem k3m1_pFault_secureB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (_hrows : M.rowsHold p_fault h) (_hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) : M.Secure p_fault h ℓ (M.execsB p_fault h) := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlab⟩ :=
    pFault_declF1
  exact f1_secureB (fun pc i hi => pFault_instr_cases hE hi) (pFault_entry hE) ho (fun q => hlab q) hc
    (fun _ => Nat.zero_and ℓ)

/-- The `Secure` leg over B (LegsGoal:34-35, B part) at `p_share`. -/
theorem k3m1_pShare_secureB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (_hrows : M.rowsHold p_share h) (_hf : h.faults = false) (hc : h.cpuFaults = false) (ℓ : Nat) :
    M.Secure p_share h ℓ (M.execsB p_share h) := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlab⟩ :=
    pShare_declF1
  exact f1_secureB (fun pc i hi => pShare_instr_cases hE hi) (pShare_entry hE) ho (fun q => hlab q) hc
    (fun _ => Nat.zero_and ℓ)

/-- The `Secure` leg over B (LegsGoal:34-35, B part) at `p_blind`. -/
theorem k3m1_pBlind_secureB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (_hrows : M.rowsHold p_blind h) (_hf : h.faults = false) (hc : h.cpuFaults = false) (ℓ : Nat) :
    M.Secure p_blind h ℓ (M.execsB p_blind h) := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlab⟩ :=
    pBlind_declF1
  exact f1_secureB (fun pc i hi => pBlind_instr_cases hE hi) (pBlind_entry hE) ho (fun q => hlab q) hc
    (fun _ => Nat.zero_and ℓ)

/-- The `Secure` leg over B (LegsGoal:34-35, B part) at `p_secret`: by the zeroed
    partner, since its answers to question `0` carry label `1`. -/
theorem k3m1_pSecret_secureB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (_hrows : M.rowsHold p_secret h) (_hf : h.faults = false) (hc : h.cpuFaults = false) (ℓ : Nat) :
    M.Secure p_secret h ℓ (M.execsB p_secret h) := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlab⟩ :=
    pSecret_declF1
  exact f1_secureB_zero (fun pc i hi => pSecret_instr_cases hE hi) (pSecret_entry hE) ho
    (fun q => hlab q) hc ℓ

/-- The `ProbGuaranteesB` leg (LegsGoal:60-62, B part) at `p_det`: vacuous. -/
theorem k3m1_pDet_probGuaranteesB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (_hrows : M.rowsHold p_det h) (_hc : h.cpuFaults = false) (ℓ : Nat) :
    ProbGuaranteesB (M.execsB p_det h) (M.decl p_det) h.outsideTouches h.wall h.isolated h.freshRandom ℓ
      (M.initDom p_det) := by
  obtain ⟨-, -, -, -, -, -, hrandom, hends, hterm, hexp, hpriv, hguess, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -⟩ := pDet_declF1
  exact f1_probGuaranteesB hrandom hends hterm hexp hpriv hguess ℓ

/-- The `ProbGuaranteesB` leg (LegsGoal:60-62, B part) at `p_fault`: vacuous. -/
theorem k3m1_pFault_probGuaranteesB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (_hrows : M.rowsHold p_fault h) (_hc : h.cpuFaults = false) (ℓ : Nat) :
    ProbGuaranteesB (M.execsB p_fault h) (M.decl p_fault) h.outsideTouches h.wall h.isolated h.freshRandom ℓ
      (M.initDom p_fault) := by
  obtain ⟨-, -, -, -, -, -, hrandom, hends, hterm, hexp, hpriv, hguess, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -⟩ := pFault_declF1
  exact f1_probGuaranteesB hrandom hends hterm hexp hpriv hguess ℓ

/-- The `ProbGuaranteesB` leg (LegsGoal:60-62, B part) at `p_share`: vacuous. -/
theorem k3m1_pShare_probGuaranteesB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (_hrows : M.rowsHold p_share h) (_hc : h.cpuFaults = false) (ℓ : Nat) :
    ProbGuaranteesB (M.execsB p_share h) (M.decl p_share) h.outsideTouches h.wall h.isolated h.freshRandom ℓ
      (M.initDom p_share) := by
  obtain ⟨-, -, -, -, -, -, hrandom, hends, hterm, hexp, hpriv, hguess, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -⟩ := pShare_declF1
  exact f1_probGuaranteesB hrandom hends hterm hexp hpriv hguess ℓ

/-- The `ProbGuaranteesB` leg (LegsGoal:60-62, B part) at `p_secret`: vacuous. -/
theorem k3m1_pSecret_probGuaranteesB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (_hrows : M.rowsHold p_secret h) (_hc : h.cpuFaults = false) (ℓ : Nat) :
    ProbGuaranteesB (M.execsB p_secret h) (M.decl p_secret) h.outsideTouches h.wall h.isolated h.freshRandom ℓ
      (M.initDom p_secret) := by
  obtain ⟨-, -, -, -, -, -, hrandom, hends, hterm, hexp, hpriv, hguess, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -⟩ := pSecret_declF1
  exact f1_probGuaranteesB hrandom hends hterm hexp hpriv hguess ℓ

/-- The `ProbGuaranteesB` leg (LegsGoal:60-62, B part) at `p_blind`: vacuous. -/
theorem k3m1_pBlind_probGuaranteesB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (_hrows : M.rowsHold p_blind h) (_hc : h.cpuFaults = false) (ℓ : Nat) :
    ProbGuaranteesB (M.execsB p_blind h) (M.decl p_blind) h.outsideTouches h.wall h.isolated h.freshRandom ℓ
      (M.initDom p_blind) := by
  obtain ⟨-, -, -, -, -, -, hrandom, hends, hterm, hexp, hpriv, hguess, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -⟩ := pBlind_declF1
  exact f1_probGuaranteesB hrandom hends hterm hexp hpriv hguess ℓ

/-- The determinism leg over B (LegsGoal:58-59, B part) at `p_fault`: vacuous. -/
theorem k3m1_pFault_deterministicB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (_hrows : M.rowsHold p_fault h) (hdet : (M.decl p_fault).deterministic = true)
    (_hc : h.cpuFaults = false) :
    DeterministicRuns (M.execsB p_fault h) (M.decl p_fault).outside :=
  f1_deterministicB_of_false pFault_declF1.2.2.2.2.1 hdet

/-- The determinism leg over B (LegsGoal:58-59, B part) at `p_share`: vacuous. -/
theorem k3m1_pShare_deterministicB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (_hrows : M.rowsHold p_share h) (hdet : (M.decl p_share).deterministic = true)
    (_hc : h.cpuFaults = false) :
    DeterministicRuns (M.execsB p_share h) (M.decl p_share).outside :=
  f1_deterministicB_of_false pShare_declF1.2.2.2.2.1 hdet

/-- The determinism leg over B (LegsGoal:58-59, B part) at `p_secret`: vacuous. -/
theorem k3m1_pSecret_deterministicB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (_hrows : M.rowsHold p_secret h) (hdet : (M.decl p_secret).deterministic = true)
    (_hc : h.cpuFaults = false) :
    DeterministicRuns (M.execsB p_secret h) (M.decl p_secret).outside :=
  f1_deterministicB_of_false pSecret_declF1.2.2.2.2.1 hdet

/-- The determinism leg over B (LegsGoal:58-59, B part) at `p_blind`: vacuous. -/
theorem k3m1_pBlind_deterministicB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (_hrows : M.rowsHold p_blind h) (hdet : (M.decl p_blind).deterministic = true)
    (_hc : h.cpuFaults = false) :
    DeterministicRuns (M.execsB p_blind h) (M.decl p_blind).outside :=
  f1_deterministicB_of_false pBlind_declF1.2.2.2.2.1 hdet

/-- The A-to-B bridge leg (LegsGoal:33) at `p_det`. -/
theorem k3m1_pDet_execsAB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_det h) {x : Execution} (hx : M.execsA p_det h x) :
    M.execsB p_det h x := by
  obtain ⟨ho, -, -, hq, -, -, -, -, -, -, -, -, hproto, -, hreach, -, hbudget, hmem, hhold, -,
    hrecover, -, -, -, hdurable, hdomains, hlab⟩ := pDet_declF1
  exact f1_execsAB (fun pc i hi => pDet_instr_cases hE hi) (pDet_entry hE) ho (fun q => hlab q)
    (fun q => hq q) hproto hreach hbudget hmem hhold hrecover hdomains hdurable rfl
    (pDet_rowsHold_faultfree hE hrows).2 hx

/-- The A-to-B bridge leg (LegsGoal:33) at `p_fault`. -/
theorem k3m1_pFault_execsAB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_fault h) {x : Execution} (hx : M.execsA p_fault h x) :
    M.execsB p_fault h x := by
  obtain ⟨ho, -, -, hq, -, -, -, -, -, -, -, -, hproto, -, hreach, -, hbudget, hmem, hhold, -,
    hrecover, -, -, -, hdurable, hdomains, hlab⟩ := pFault_declF1
  exact f1_execsAB (fun pc i hi => pFault_instr_cases hE hi) (pFault_entry hE) ho
    (fun q => hlab q) (fun q => hq q) hproto hreach hbudget hmem hhold hrecover hdomains
    hdurable rfl (pFault_rowsHold_cpuFaults hE hrows) hx

/-- The A-to-B bridge leg (LegsGoal:33) at `p_share`. -/
theorem k3m1_pShare_execsAB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_share h) {x : Execution} (hx : M.execsA p_share h x) :
    M.execsB p_share h x := by
  obtain ⟨ho, -, -, hq, -, -, -, -, -, -, -, -, hproto, -, hreach, -, hbudget, hmem, hhold, -,
    hrecover, -, -, -, hdurable, hdomains, hlab⟩ := pShare_declF1
  exact f1_execsAB (fun pc i hi => pShare_instr_cases hE hi) (pShare_entry hE) ho
    (fun q => hlab q) (fun q => hq q) hproto hreach hbudget hmem hhold hrecover hdomains
    hdurable rfl (pShare_rowsHold_faultfree hE hrows).2 hx

/-- The A-to-B bridge leg (LegsGoal:33) at `p_secret`. -/
theorem k3m1_pSecret_execsAB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_secret h) {x : Execution} (hx : M.execsA p_secret h x) :
    M.execsB p_secret h x := by
  obtain ⟨ho, -, -, hq, -, -, -, -, -, -, -, -, hproto, -, hreach, -, hbudget, hmem, hhold, -,
    hrecover, -, -, -, hdurable, hdomains, hlab⟩ := pSecret_declF1
  exact f1_execsAB (fun pc i hi => pSecret_instr_cases hE hi) (pSecret_entry hE) ho
    (fun q => hlab q) (fun q => hq q) hproto hreach hbudget hmem hhold hrecover hdomains
    hdurable rfl (pSecret_rowsHold_faultfree hE hrows).2 hx

/-- The A-to-B bridge leg (LegsGoal:33) at `p_blind`. -/
theorem k3m1_pBlind_execsAB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_blind h) {x : Execution} (hx : M.execsA p_blind h x) :
    M.execsB p_blind h x := by
  obtain ⟨ho, -, -, hq, -, -, -, -, -, -, -, -, hproto, -, hreach, -, hbudget, hmem, hhold, -,
    hrecover, -, -, -, hdurable, hdomains, hlab⟩ := pBlind_declF1
  exact f1_execsAB (fun pc i hi => pBlind_instr_cases hE hi) (pBlind_entry hE) ho (fun q => hlab q)
    (fun q => hq q) hproto hreach hbudget hmem hhold hrecover hdomains hdurable rfl
    (pBlind_rowsHold_faultfree hE hrows).2 hx

/-- The `RefinesIdeal` leg over A (LegsGoal:38, first conjunct) at `p_det`. -/
theorem k3m1_pDet_refinesIdealA {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_det h) :
    IdealRun.RefinesIdeal (impl M p_det h) (M.init p_det) := by
  obtain ⟨ho, -, -, hq, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, -⟩ := pDet_declF1
  exact f1_refinesIdealA (pDet_rowsHold_faultfree hE hrows).2 (pDet_instr hE)
    (fun pc i hi => pDet_instr_cases hE hi) (pDet_entry hE) ho (fun q => hq q) hdomains hdurable

/-- The `RefinesIdeal` leg over A (LegsGoal:38, first conjunct) at `p_fault`. -/
theorem k3m1_pFault_refinesIdealA {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_fault h) :
    IdealRun.RefinesIdeal (impl M p_fault h) (M.init p_fault) := by
  obtain ⟨ho, -, -, hq, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, -⟩ := pFault_declF1
  exact f1_refinesIdealA (pFault_rowsHold_cpuFaults hE hrows) (pFault_instr hE)
    (fun pc i hi => pFault_instr_cases hE hi) (pFault_entry hE) ho (fun q => hq q) hdomains
    hdurable

/-- The `RefinesIdeal` leg over A (LegsGoal:38, first conjunct) at `p_share`. -/
theorem k3m1_pShare_refinesIdealA {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_share h) :
    IdealRun.RefinesIdeal (impl M p_share h) (M.init p_share) := by
  obtain ⟨ho, -, -, hq, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, -⟩ := pShare_declF1
  exact f1_refinesIdealA (pShare_rowsHold_faultfree hE hrows).2 (pShare_instr hE)
    (fun pc i hi => pShare_instr_cases hE hi) (pShare_entry hE) ho (fun q => hq q) hdomains
    hdurable

/-- The `RefinesIdeal` leg over A (LegsGoal:38, first conjunct) at `p_secret`. -/
theorem k3m1_pSecret_refinesIdealA {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_secret h) :
    IdealRun.RefinesIdeal (impl M p_secret h) (M.init p_secret) := by
  obtain ⟨ho, -, -, hq, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, -⟩ := pSecret_declF1
  exact f1_refinesIdealA (pSecret_rowsHold_faultfree hE hrows).2 (pSecret_instr hE)
    (fun pc i hi => pSecret_instr_cases hE hi) (pSecret_entry hE) ho (fun q => hq q) hdomains
    hdurable

/-- The `RefinesIdeal` leg over A (LegsGoal:38, first conjunct) at `p_blind`. -/
theorem k3m1_pBlind_refinesIdealA {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_blind h) :
    IdealRun.RefinesIdeal (impl M p_blind h) (M.init p_blind) := by
  obtain ⟨ho, -, -, hq, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable,
    hdomains, -⟩ := pBlind_declF1
  exact f1_refinesIdealA (pBlind_rowsHold_faultfree hE hrows).2 (pBlind_instr hE)
    (fun pc i hi => pBlind_instr_cases hE hi) (pBlind_entry hE) ho (fun q => hq q) hdomains
    hdurable

end Gabbro.Core.Goal.M1.FamB
