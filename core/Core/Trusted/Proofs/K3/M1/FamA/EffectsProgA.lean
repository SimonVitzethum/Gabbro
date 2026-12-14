module

public import Core.Trusted.Proofs.K3.M1.FamA.EffectsA
public import Core.Trusted.Proofs.K3.M1.FamA.DeclFacts

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The effects, flows, answers and site-reach legs over machine A for the five F1 programs
  (assignment K3-W1a), by instantiation of the common F1 form.  `p_blind` has effects,
  answers and site reach, but no flows leg: its send carries label `1` on channel `0`.
-/

/-- The site of each address of `p_det`: address `1` alone, at site `0`. -/
theorem pDet_siteOfAddr : ∀ pc, siteOfAddr p_det pc = if pc = 1 then some 0 else none :=
  f1_siteOfAddr (ds := pDetD) (ss0 := p0Send) (ss1 := .jump 1) (K := 1) pDet_textOk
    (by simp only [pDetD, List.length_cons, List.length_nil]; omega) rfl
    (by simp only [p0Send]; exact lineSites_printStmt_send) lineSites_printStmt_jump

/-- The site of each address of `p_fault`: address `1` alone, at site `0`. -/
theorem pFault_siteOfAddr : ∀ pc, siteOfAddr p_fault pc = if pc = 1 then some 0 else none :=
  f1_siteOfAddr (ds := pFaultD) (ss0 := p0Send) (ss1 := .jump 1) (K := 1) pFault_textOk
    (by simp only [pFaultD, List.length_cons, List.length_nil]; omega) rfl
    (by simp only [p0Send]; exact lineSites_printStmt_send) lineSites_printStmt_jump

/-- The site of each address of `p_share`: address `1` alone, at site `0`. -/
theorem pShare_siteOfAddr : ∀ pc, siteOfAddr p_share pc = if pc = 1 then some 0 else none :=
  f1_siteOfAddr (ds := pShareD) (ss0 := p0Send) (ss1 := .jump 1) (K := 1) pShare_textOk
    (by simp only [pShareD, List.length_cons, List.length_nil]; omega) rfl
    (by simp only [p0Send]; exact lineSites_printStmt_send) lineSites_printStmt_jump

/-- The site of each address of `p_secret`: address `1` alone, at site `0`. -/
theorem pSecret_siteOfAddr : ∀ pc, siteOfAddr p_secret pc = if pc = 1 then some 0 else none :=
  f1_siteOfAddr (ds := pSecretD) (ss0 := p0Send) (ss1 := .jump 1) (K := 1) pSecret_textOk
    (by simp only [pSecretD, List.length_cons, List.length_nil]; omega) rfl
    (by simp only [p0Send]; exact lineSites_printStmt_send) lineSites_printStmt_jump

/-- The site of each address of `p_blind`: address `2` alone, at site `0`. -/
theorem pBlind_siteOfAddr : ∀ pc, siteOfAddr p_blind pc = if pc = 2 then some 0 else none :=
  f1_siteOfAddr (ds := pBlindD) (ss0 := .send (.num 0) (.num 0) 1 0 false none)
    (ss1 := .jump 2) (K := 2) pBlind_textOk
    (by simp only [pBlindD, List.length_cons, List.length_nil]; omega) rfl
    lineSites_printStmt_send lineSites_printStmt_jump

/-- No context of an F1 program is a device context, as each declares no device. -/
theorem f1_not_device {p : String} (hdev : devicesOfText p = []) :
    ∀ c, deviceCtx p c = false :=
  fun c => by simp only [deviceCtx, hdev, List.any_nil]

/-- Effects and answers over A for an F1 program, from its site pinning. -/
theorem f1_effects_bundle {M : CodeModel} {p : String} {K Ls : Nat}
    (hF : F1Facts (M.code p) (M.decl p) K Ls)
    (hu0 : F1Inv (M.decl p) K (M.init p))
    (hSi : ∀ pc, M.siteOf p pc = siteOfAddr p pc)
    (hsite : ∀ pc, siteOfAddr p pc = if pc = K then some 0 else none)
    (hsites : sitesOf p = [[Effect.send]])
    (hdev : devicesOfText p = [])
    {h : Hw} (hc : h.cpuFaults = false) :
    EffectsFaithful (M.step p h) (M.init p) (sitesOf p) (M.siteOf p) (deviceCtx p) ∧
      AnswersCurrent (M.step p h) (M.code p) (M.init p) :=
  ⟨f1_effectsA hF hu0 (fun pc => by rw [hSi]; exact hsite pc) hsites (f1_not_device hdev) hc,
    f1_answersA hF hu0 hc⟩

/-- The effects leg for `p_det`. -/
theorem k3m1_p_det_effectsA {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    (hSi : ∀ pc, M.siteOf p_det pc = siteOfAddr p_det pc)
    {h : Hw} (_hrows : M.rowsHold p_det h) (_hf : h.faults = false) (hc : h.cpuFaults = false) :
    EffectsFaithful (M.step p_det h) (M.init p_det) (sitesOf p_det) (M.siteOf p_det)
      (deviceCtx p_det) :=
  (f1_effects_bundle (f1Facts_mk hE pDet_devices pDet_instr pDet_entry pDet_declFacts.1)
    (f1Inv_init (f1Facts_mk hE pDet_devices pDet_instr pDet_entry pDet_declFacts.1).entry
      pDet_domains pDet_text.2.2.2.2) hSi pDet_siteOfAddr pDet_sites pDet_devices hc).1

/-- The answers leg for `p_det`. -/
theorem k3m1_p_det_answersA {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    (hSi : ∀ pc, M.siteOf p_det pc = siteOfAddr p_det pc)
    {h : Hw} (_hrows : M.rowsHold p_det h) (_hf : h.faults = false) (hc : h.cpuFaults = false) :
    AnswersCurrent (M.step p_det h) (M.code p_det) (M.init p_det) :=
  (f1_effects_bundle (f1Facts_mk hE pDet_devices pDet_instr pDet_entry pDet_declFacts.1)
    (f1Inv_init (f1Facts_mk hE pDet_devices pDet_instr pDet_entry pDet_declFacts.1).entry
      pDet_domains pDet_text.2.2.2.2) hSi pDet_siteOfAddr pDet_sites pDet_devices hc).2

/-- The flows leg for `p_det`. -/
theorem k3m1_p_det_flowsA {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_det h) (_hf : h.faults = false) (hc : h.cpuFaults = false) :
    FlowsKept (M.step p_det h) (M.code p_det) (M.decl p_det).level (M.init p_det) :=
  f1_flowsA (f1Facts_mk hE pDet_devices pDet_instr pDet_entry pDet_declFacts.1)
    (f1Inv_init (f1Facts_mk hE pDet_devices pDet_instr pDet_entry pDet_declFacts.1).entry
      pDet_domains pDet_text.2.2.2.2) hc

/-- The site-reach leg for `p_det`. -/
theorem k3m1_p_det_siteReached {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    (hSi : ∀ pc, M.siteOf p_det pc = siteOfAddr p_det pc) :
    ∀ s, s < (sitesOf p_det).length →
      ∃ h, M.rowsHold p_det h ∧
        SiteReached (M.step p_det h) (M.init p_det) (M.siteOf p_det) (deviceCtx p_det) s :=
  f1_siteReached (f1Facts_mk hE pDet_devices pDet_instr pDet_entry pDet_declFacts.1)
    (f1Inv_init (f1Facts_mk hE pDet_devices pDet_instr pDet_entry pDet_declFacts.1).entry
      pDet_domains pDet_text.2.2.2.2)
    (fun pc => by rw [hSi]; exact pDet_siteOfAddr pc) pDet_sites (f1_not_device pDet_devices)
    (pDet_rowsHold_witness hE)

/-- The effects leg for `p_fault`. -/
theorem k3m1_p_fault_effectsA {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    (hSi : ∀ pc, M.siteOf p_fault pc = siteOfAddr p_fault pc)
    {h : Hw} (_hrows : M.rowsHold p_fault h) (_hf : h.faults = false) (hc : h.cpuFaults = false) :
    EffectsFaithful (M.step p_fault h) (M.init p_fault) (sitesOf p_fault) (M.siteOf p_fault)
      (deviceCtx p_fault) :=
  (f1_effects_bundle (f1Facts_mk hE pFault_devices pFault_instr pFault_entry pFault_declFacts.1)
    (f1Inv_init (f1Facts_mk hE pFault_devices pFault_instr pFault_entry pFault_declFacts.1).entry
      pFault_domains pFault_text.2.2.2.2) hSi pFault_siteOfAddr pFault_sites pFault_devices hc).1

/-- The answers leg for `p_fault`. -/
theorem k3m1_p_fault_answersA {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    (hSi : ∀ pc, M.siteOf p_fault pc = siteOfAddr p_fault pc)
    {h : Hw} (_hrows : M.rowsHold p_fault h) (_hf : h.faults = false) (hc : h.cpuFaults = false) :
    AnswersCurrent (M.step p_fault h) (M.code p_fault) (M.init p_fault) :=
  (f1_effects_bundle (f1Facts_mk hE pFault_devices pFault_instr pFault_entry pFault_declFacts.1)
    (f1Inv_init (f1Facts_mk hE pFault_devices pFault_instr pFault_entry pFault_declFacts.1).entry
      pFault_domains pFault_text.2.2.2.2) hSi pFault_siteOfAddr pFault_sites pFault_devices hc).2

/-- The flows leg for `p_fault`. -/
theorem k3m1_p_fault_flowsA {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_fault h) (_hf : h.faults = false) (hc : h.cpuFaults = false) :
    FlowsKept (M.step p_fault h) (M.code p_fault) (M.decl p_fault).level (M.init p_fault) :=
  f1_flowsA (f1Facts_mk hE pFault_devices pFault_instr pFault_entry pFault_declFacts.1)
    (f1Inv_init (f1Facts_mk hE pFault_devices pFault_instr pFault_entry pFault_declFacts.1).entry
      pFault_domains pFault_text.2.2.2.2) hc

/-- The site-reach leg for `p_fault`: a fault-free hardware also satisfies its one row. -/
theorem k3m1_p_fault_siteReached {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    (hSi : ∀ pc, M.siteOf p_fault pc = siteOfAddr p_fault pc) :
    ∀ s, s < (sitesOf p_fault).length →
      ∃ h, M.rowsHold p_fault h ∧
        SiteReached (M.step p_fault h) (M.init p_fault) (M.siteOf p_fault) (deviceCtx p_fault) s := by
  have hwit : ∃ h, M.rowsHold p_fault h ∧ h.faults = false ∧ h.cpuFaults = false := by
    obtain ⟨h, hplat, hf, hcpu, -, hb, h5, h15, h7⟩ := f1_hw_witness false false
    refine ⟨h, ⟨?_, hplat, ?_⟩, hf, hcpu⟩
    · intro i hi
      rw [pFault_rowsOf hE] at hi
      simp only [List.mem_singleton] at hi
      subst hi
      exact h7
    · rw [hb, f1_blind_false_of_os_zero pFault_text.2.2.1]
  exact f1_siteReached (f1Facts_mk hE pFault_devices pFault_instr pFault_entry pFault_declFacts.1)
    (f1Inv_init (f1Facts_mk hE pFault_devices pFault_instr pFault_entry pFault_declFacts.1).entry
      pFault_domains pFault_text.2.2.2.2)
    (fun pc => by rw [hSi]; exact pFault_siteOfAddr pc) pFault_sites
    (f1_not_device pFault_devices) hwit

/-- The effects leg for `p_share`. -/
theorem k3m1_p_share_effectsA {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    (hSi : ∀ pc, M.siteOf p_share pc = siteOfAddr p_share pc)
    {h : Hw} (_hrows : M.rowsHold p_share h) (_hf : h.faults = false) (hc : h.cpuFaults = false) :
    EffectsFaithful (M.step p_share h) (M.init p_share) (sitesOf p_share) (M.siteOf p_share)
      (deviceCtx p_share) :=
  (f1_effects_bundle (f1Facts_mk hE pShare_devices pShare_instr pShare_entry pShare_declFacts.1)
    (f1Inv_init (f1Facts_mk hE pShare_devices pShare_instr pShare_entry pShare_declFacts.1).entry
      pShare_domains pShare_text.2.2.2.2) hSi pShare_siteOfAddr pShare_sites pShare_devices hc).1

/-- The answers leg for `p_share`. -/
theorem k3m1_p_share_answersA {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    (hSi : ∀ pc, M.siteOf p_share pc = siteOfAddr p_share pc)
    {h : Hw} (_hrows : M.rowsHold p_share h) (_hf : h.faults = false) (hc : h.cpuFaults = false) :
    AnswersCurrent (M.step p_share h) (M.code p_share) (M.init p_share) :=
  (f1_effects_bundle (f1Facts_mk hE pShare_devices pShare_instr pShare_entry pShare_declFacts.1)
    (f1Inv_init (f1Facts_mk hE pShare_devices pShare_instr pShare_entry pShare_declFacts.1).entry
      pShare_domains pShare_text.2.2.2.2) hSi pShare_siteOfAddr pShare_sites pShare_devices hc).2

/-- The flows leg for `p_share`. -/
theorem k3m1_p_share_flowsA {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_share h) (_hf : h.faults = false) (hc : h.cpuFaults = false) :
    FlowsKept (M.step p_share h) (M.code p_share) (M.decl p_share).level (M.init p_share) :=
  f1_flowsA (f1Facts_mk hE pShare_devices pShare_instr pShare_entry pShare_declFacts.1)
    (f1Inv_init (f1Facts_mk hE pShare_devices pShare_instr pShare_entry pShare_declFacts.1).entry
      pShare_domains pShare_text.2.2.2.2) hc

/-- The site-reach leg for `p_share`. -/
theorem k3m1_p_share_siteReached {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    (hSi : ∀ pc, M.siteOf p_share pc = siteOfAddr p_share pc) :
    ∀ s, s < (sitesOf p_share).length →
      ∃ h, M.rowsHold p_share h ∧
        SiteReached (M.step p_share h) (M.init p_share) (M.siteOf p_share) (deviceCtx p_share) s :=
  f1_siteReached (f1Facts_mk hE pShare_devices pShare_instr pShare_entry pShare_declFacts.1)
    (f1Inv_init (f1Facts_mk hE pShare_devices pShare_instr pShare_entry pShare_declFacts.1).entry
      pShare_domains pShare_text.2.2.2.2)
    (fun pc => by rw [hSi]; exact pShare_siteOfAddr pc) pShare_sites (f1_not_device pShare_devices)
    (pShare_rowsHold_witness hE)

/-- The effects leg for `p_secret`. -/
theorem k3m1_p_secret_effectsA {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    (hSi : ∀ pc, M.siteOf p_secret pc = siteOfAddr p_secret pc)
    {h : Hw} (_hrows : M.rowsHold p_secret h) (_hf : h.faults = false) (hc : h.cpuFaults = false) :
    EffectsFaithful (M.step p_secret h) (M.init p_secret) (sitesOf p_secret) (M.siteOf p_secret)
      (deviceCtx p_secret) :=
  (f1_effects_bundle (f1Facts_mk hE pSecret_devices pSecret_instr pSecret_entry pSecret_declFacts.1)
    (f1Inv_init (f1Facts_mk hE pSecret_devices pSecret_instr pSecret_entry pSecret_declFacts.1).entry
      pSecret_domains pSecret_text.2.2.2.2) hSi pSecret_siteOfAddr pSecret_sites pSecret_devices hc).1

/-- The answers leg for `p_secret`. -/
theorem k3m1_p_secret_answersA {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    (hSi : ∀ pc, M.siteOf p_secret pc = siteOfAddr p_secret pc)
    {h : Hw} (_hrows : M.rowsHold p_secret h) (_hf : h.faults = false) (hc : h.cpuFaults = false) :
    AnswersCurrent (M.step p_secret h) (M.code p_secret) (M.init p_secret) :=
  (f1_effects_bundle (f1Facts_mk hE pSecret_devices pSecret_instr pSecret_entry pSecret_declFacts.1)
    (f1Inv_init (f1Facts_mk hE pSecret_devices pSecret_instr pSecret_entry pSecret_declFacts.1).entry
      pSecret_domains pSecret_text.2.2.2.2) hSi pSecret_siteOfAddr pSecret_sites pSecret_devices hc).2

/-- The flows leg for `p_secret`. -/
theorem k3m1_p_secret_flowsA {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_secret h) (_hf : h.faults = false) (hc : h.cpuFaults = false) :
    FlowsKept (M.step p_secret h) (M.code p_secret) (M.decl p_secret).level (M.init p_secret) :=
  f1_flowsA (f1Facts_mk hE pSecret_devices pSecret_instr pSecret_entry pSecret_declFacts.1)
    (f1Inv_init (f1Facts_mk hE pSecret_devices pSecret_instr pSecret_entry pSecret_declFacts.1).entry
      pSecret_domains pSecret_text.2.2.2.2) hc

/-- The site-reach leg for `p_secret`. -/
theorem k3m1_p_secret_siteReached {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    (hSi : ∀ pc, M.siteOf p_secret pc = siteOfAddr p_secret pc) :
    ∀ s, s < (sitesOf p_secret).length →
      ∃ h, M.rowsHold p_secret h ∧
        SiteReached (M.step p_secret h) (M.init p_secret) (M.siteOf p_secret) (deviceCtx p_secret) s :=
  f1_siteReached (f1Facts_mk hE pSecret_devices pSecret_instr pSecret_entry pSecret_declFacts.1)
    (f1Inv_init (f1Facts_mk hE pSecret_devices pSecret_instr pSecret_entry pSecret_declFacts.1).entry
      pSecret_domains pSecret_text.2.2.2.2)
    (fun pc => by rw [hSi]; exact pSecret_siteOfAddr pc) pSecret_sites
    (f1_not_device pSecret_devices) (pSecret_rowsHold_witness hE)

/-- The effects leg for `p_blind`. -/
theorem k3m1_p_blind_effectsA {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    (hSi : ∀ pc, M.siteOf p_blind pc = siteOfAddr p_blind pc)
    {h : Hw} (_hrows : M.rowsHold p_blind h) (_hf : h.faults = false) (hc : h.cpuFaults = false) :
    EffectsFaithful (M.step p_blind h) (M.init p_blind) (sitesOf p_blind) (M.siteOf p_blind)
      (deviceCtx p_blind) :=
  (f1_effects_bundle (f1Facts_mk hE pBlind_devices pBlind_instr pBlind_entry pBlind_declFacts.1)
    (f1Inv_init (f1Facts_mk hE pBlind_devices pBlind_instr pBlind_entry pBlind_declFacts.1).entry
      pBlind_domains pBlind_text.2.2.2.2) hSi pBlind_siteOfAddr pBlind_sites pBlind_devices hc).1

/-- The answers leg for `p_blind`. -/
theorem k3m1_p_blind_answersA {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    (hSi : ∀ pc, M.siteOf p_blind pc = siteOfAddr p_blind pc)
    {h : Hw} (_hrows : M.rowsHold p_blind h) (_hf : h.faults = false) (hc : h.cpuFaults = false) :
    AnswersCurrent (M.step p_blind h) (M.code p_blind) (M.init p_blind) :=
  (f1_effects_bundle (f1Facts_mk hE pBlind_devices pBlind_instr pBlind_entry pBlind_declFacts.1)
    (f1Inv_init (f1Facts_mk hE pBlind_devices pBlind_instr pBlind_entry pBlind_declFacts.1).entry
      pBlind_domains pBlind_text.2.2.2.2) hSi pBlind_siteOfAddr pBlind_sites pBlind_devices hc).2

/-- The site-reach leg for `p_blind`. -/
theorem k3m1_p_blind_siteReached {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    (hSi : ∀ pc, M.siteOf p_blind pc = siteOfAddr p_blind pc) :
    ∀ s, s < (sitesOf p_blind).length →
      ∃ h, M.rowsHold p_blind h ∧
        SiteReached (M.step p_blind h) (M.init p_blind) (M.siteOf p_blind) (deviceCtx p_blind) s :=
  f1_siteReached (f1Facts_mk hE pBlind_devices pBlind_instr pBlind_entry pBlind_declFacts.1)
    (f1Inv_init (f1Facts_mk hE pBlind_devices pBlind_instr pBlind_entry pBlind_declFacts.1).entry
      pBlind_domains pBlind_text.2.2.2.2)
    (fun pc => by rw [hSi]; exact pBlind_siteOfAddr pc) pBlind_sites (f1_not_device pBlind_devices)
    (pBlind_rowsHold_witness hE)

end Gabbro.Core.Goal.M1.FamA
