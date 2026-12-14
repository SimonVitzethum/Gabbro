module

public import Core.Trusted.Proofs.K3.M1.FamA.ProbGoal

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The probabilistic guarantees and the vacuous deterministic, shares and masked-faults legs
  over machine A for the F1 family (assignment K3-W1a): no F1 program declares a random
  question or a probabilistic bound, so `ProbGuarantees` is vacuous for all five; likewise
  determinism is declared by `p_det` alone, a share by `p_share` alone and faults by
  `p_fault` alone, so the corresponding legs are vacuous for the other four programs.  The
  three non-vacuous legs (`p_det` determinism, `p_share` shares, `p_fault` masked faults)
  remain open and are named in the assignment report.
-/

/-- The probabilistic guarantees over A are vacuous for a declaration with no bound. -/
theorem f1_probGuarantees {code : Code} {decl : Decl} {h : Hw} {u0 : CSys}
    (hrandom : ∀ q, decl.random q = []) (hends : decl.ends = [])
    (hterm : ∀ c, decl.terminates c = false) (hexp : ∀ c, decl.expected c = none)
    (hpriv : ∀ q, decl.privacy q = none) (hguess : ∀ q, decl.guess q = none) (ℓ : Nat) :
    ProbGuarantees code decl h u0 ℓ := by
  refine ⟨?_, ?_⟩
  · intro q ws hws hne
    rw [hrandom q] at hws
    subst hws
    exact (hne rfl).elim
  · intro A _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c n p r hmem
      rw [hends] at hmem
      cases hmem
    · intro c ht
      rw [hterm c] at ht
      cases ht
    · intro c b hexp'
      rw [hexp c] at hexp'
      cases hexp'
    · intro q p r A' hpriv'
      rw [hpriv q] at hpriv'
      cases hpriv'
    · intro q p r b hguess'
      rw [hguess q] at hguess'
      cases hguess'

/-- The ProbGuarantees leg for `p_det`. -/
theorem k3m1_p_det_probGuarantees {M : CodeModel} {h : Hw}
    (_hrows : M.rowsHold p_det h) (_hc : h.cpuFaults = false) (ℓ : Nat) :
    ProbGuarantees (M.code p_det) (M.decl p_det) h (M.init p_det) ℓ :=
  f1_probGuarantees pDet_declFacts.2.2.2.2.2.2.2.2.2.1 pDet_declFacts.2.2.2.2.2.2.2.2.2.2.1
    pDet_declFacts.2.2.2.2.2.2.2.2.2.2.2.1 pDet_declFacts.2.2.2.2.2.2.2.2.2.2.2.2.1
    pDet_declFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pDet_declFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ℓ

/-- The ProbGuarantees leg for `p_fault`. -/
theorem k3m1_p_fault_probGuarantees {M : CodeModel} {h : Hw}
    (_hrows : M.rowsHold p_fault h) (_hc : h.cpuFaults = false) (ℓ : Nat) :
    ProbGuarantees (M.code p_fault) (M.decl p_fault) h (M.init p_fault) ℓ :=
  f1_probGuarantees pFault_declFacts.2.2.2.2.2.2.2.2.2.1 pFault_declFacts.2.2.2.2.2.2.2.2.2.2.1
    pFault_declFacts.2.2.2.2.2.2.2.2.2.2.2.1 pFault_declFacts.2.2.2.2.2.2.2.2.2.2.2.2.1
    pFault_declFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pFault_declFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ℓ

/-- The ProbGuarantees leg for `p_share`. -/
theorem k3m1_p_share_probGuarantees {M : CodeModel} {h : Hw}
    (_hrows : M.rowsHold p_share h) (_hc : h.cpuFaults = false) (ℓ : Nat) :
    ProbGuarantees (M.code p_share) (M.decl p_share) h (M.init p_share) ℓ :=
  f1_probGuarantees pShare_declFacts.2.2.2.2.2.2.2.2.2.1 pShare_declFacts.2.2.2.2.2.2.2.2.2.2.1
    pShare_declFacts.2.2.2.2.2.2.2.2.2.2.2.1 pShare_declFacts.2.2.2.2.2.2.2.2.2.2.2.2.1
    pShare_declFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pShare_declFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ℓ

/-- The ProbGuarantees leg for `p_secret`. -/
theorem k3m1_p_secret_probGuarantees {M : CodeModel} {h : Hw}
    (_hrows : M.rowsHold p_secret h) (_hc : h.cpuFaults = false) (ℓ : Nat) :
    ProbGuarantees (M.code p_secret) (M.decl p_secret) h (M.init p_secret) ℓ :=
  f1_probGuarantees pSecret_declFacts.2.2.2.2.2.2.2.2.2.1 pSecret_declFacts.2.2.2.2.2.2.2.2.2.2.1
    pSecret_declFacts.2.2.2.2.2.2.2.2.2.2.2.1 pSecret_declFacts.2.2.2.2.2.2.2.2.2.2.2.2.1
    pSecret_declFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pSecret_declFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ℓ

/-- The ProbGuarantees leg for `p_blind`. -/
theorem k3m1_p_blind_probGuarantees {M : CodeModel} {h : Hw}
    (_hrows : M.rowsHold p_blind h) (_hc : h.cpuFaults = false) (ℓ : Nat) :
    ProbGuarantees (M.code p_blind) (M.decl p_blind) h (M.init p_blind) ℓ :=
  f1_probGuarantees pBlind_declFacts.2.2.2.2.2.2.2.2.2.1 pBlind_declFacts.2.2.2.2.2.2.2.2.2.2.1
    pBlind_declFacts.2.2.2.2.2.2.2.2.2.2.2.1 pBlind_declFacts.2.2.2.2.2.2.2.2.2.2.2.2.1
    pBlind_declFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pBlind_declFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ℓ

/-- `p_fault` declares no determinism. -/
theorem pFault_not_deterministic : (Decl.ofText p_fault).deterministic = false := by
  simp only [p_fault, decl_deterministic_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
  simp only [pFaultD]
  rfl

/-- `p_share` declares no determinism. -/
theorem pShare_not_deterministic : (Decl.ofText p_share).deterministic = false := by
  simp only [p_share, decl_deterministic_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
  simp only [pShareD]
  rfl

/-- `p_secret` declares no determinism. -/
theorem pSecret_not_deterministic : (Decl.ofText p_secret).deterministic = false := by
  simp only [p_secret, decl_deterministic_printTextOf pSecret_declPrintable pSecret_textOk
    pSecret_ne]
  simp only [pSecretD]
  rfl

/-- `p_blind` declares no determinism. -/
theorem pBlind_not_deterministic : (Decl.ofText p_blind).deterministic = false := by
  simp only [p_blind, decl_deterministic_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
  simp only [pBlindD, List.any_cons, List.any_nil]
  rfl

/-- Determinism over A is vacuous for a program that declares none. -/
theorem f1_deterministic_vacuous {M : CodeModel} {p : String} {h : Hw}
    (hdet : (M.decl p).deterministic = false) :
    (M.decl p).deterministic = true → DeterministicRuns (M.execsA p h) (M.decl p).outside := by
  intro ht
  rw [hdet] at ht
  cases ht

/-- The deterministic leg for `p_fault` is vacuous: it declares none. -/
theorem k3m1_p_fault_deterministic {M : CodeModel} {h : Hw} :
    (M.decl p_fault).deterministic = true →
      DeterministicRuns (M.execsA p_fault h) (M.decl p_fault).outside :=
  f1_deterministic_vacuous pFault_not_deterministic

/-- The deterministic leg for `p_share` is vacuous: it declares none. -/
theorem k3m1_p_share_deterministic {M : CodeModel} {h : Hw} :
    (M.decl p_share).deterministic = true →
      DeterministicRuns (M.execsA p_share h) (M.decl p_share).outside :=
  f1_deterministic_vacuous pShare_not_deterministic

/-- The deterministic leg for `p_secret` is vacuous: it declares none. -/
theorem k3m1_p_secret_deterministic {M : CodeModel} {h : Hw} :
    (M.decl p_secret).deterministic = true →
      DeterministicRuns (M.execsA p_secret h) (M.decl p_secret).outside :=
  f1_deterministic_vacuous pSecret_not_deterministic

/-- The deterministic leg for `p_blind` is vacuous: it declares none. -/
theorem k3m1_p_blind_deterministic {M : CodeModel} {h : Hw} :
    (M.decl p_blind).deterministic = true →
      DeterministicRuns (M.execsA p_blind h) (M.decl p_blind).outside :=
  f1_deterministic_vacuous pBlind_not_deterministic

/-- `p_det` declares no share. -/
theorem pDet_share_none : ∀ d, (Decl.ofText p_det).share d = none := by
  intro d
  simp only [p_det, decl_share_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
  simp only [pDetD, List.foldl_cons, List.foldl_nil]

/-- `p_fault` declares no share. -/
theorem pFault_share_none : ∀ d, (Decl.ofText p_fault).share d = none := by
  intro d
  simp only [p_fault, decl_share_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
  simp only [pFaultD, List.foldl_cons, List.foldl_nil]

/-- `p_secret` declares no share. -/
theorem pSecret_share_none : ∀ d, (Decl.ofText p_secret).share d = none := by
  intro d
  simp only [p_secret, decl_share_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne]
  simp only [pSecretD, List.foldl_cons, List.foldl_nil]

/-- `p_blind` declares no share. -/
theorem pBlind_share_none : ∀ d, (Decl.ofText p_blind).share d = none := by
  intro d
  simp only [p_blind, decl_share_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
  simp only [pBlindD, List.foldl_cons, List.foldl_cons, List.foldl_nil]

/-- Shares over A are vacuous for a declaration with no share. -/
theorem f1_shares_vacuous {code : Code} {decl : Decl} {h : Hw} {u0 : CSys}
    {device : Ctx → Bool} (hshare : ∀ d, decl.share d = none) :
    SharesKept code decl h u0 device := by
  refine ⟨?_, ?_⟩
  · intro es u c n _ _ _ _ _ hsh _
    have hnone := hshare (u.ref.dom c)
    rw [hnone] at hsh
    cases hsh
  · intro k state label _ _ _ _ _ i c n _ _ _ _ hsh _
    have hnone := hshare ((state i).ref.dom c)
    rw [hnone] at hsh
    cases hsh

/-- The shares leg for `p_det` is vacuous: it declares none. -/
theorem k3m1_p_det_shares {M : CodeModel} {h : Hw} :
    SharesKept (M.code p_det) (M.decl p_det) h (M.init p_det) (deviceCtx p_det) :=
  f1_shares_vacuous pDet_share_none

/-- The shares leg for `p_fault` is vacuous: it declares none. -/
theorem k3m1_p_fault_shares {M : CodeModel} {h : Hw} :
    SharesKept (M.code p_fault) (M.decl p_fault) h (M.init p_fault) (deviceCtx p_fault) :=
  f1_shares_vacuous pFault_share_none

/-- The shares leg for `p_secret` is vacuous: it declares none. -/
theorem k3m1_p_secret_shares {M : CodeModel} {h : Hw} :
    SharesKept (M.code p_secret) (M.decl p_secret) h (M.init p_secret) (deviceCtx p_secret) :=
  f1_shares_vacuous pSecret_share_none

/-- The shares leg for `p_blind` is vacuous: it declares none. -/
theorem k3m1_p_blind_shares {M : CodeModel} {h : Hw} :
    SharesKept (M.code p_blind) (M.decl p_blind) h (M.init p_blind) (deviceCtx p_blind) :=
  f1_shares_vacuous pBlind_share_none

/-- `p_det` declares no faults. -/
theorem pDet_faults_none : (Decl.ofText p_det).faults = none := by
  simp only [p_det, decl_faults_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
  simp only [pDetD, List.foldl_cons, List.foldl_nil]

/-- `p_share` declares no faults. -/
theorem pShare_faults_none : (Decl.ofText p_share).faults = none := by
  simp only [p_share, decl_faults_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
  simp only [pShareD, List.foldl_cons, List.foldl_nil]

/-- `p_secret` declares no faults. -/
theorem pSecret_faults_none : (Decl.ofText p_secret).faults = none := by
  simp only [p_secret, decl_faults_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne]
  simp only [pSecretD, List.foldl_cons, List.foldl_nil]

/-- `p_blind` declares no faults. -/
theorem pBlind_faults_none : (Decl.ofText p_blind).faults = none := by
  simp only [p_blind, decl_faults_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
  simp only [pBlindD, List.foldl_cons, List.foldl_cons, List.foldl_nil]

/-- Masked faults over A are vacuous for a declaration with none. -/
theorem f1_faultsMasked_vacuous {M : CodeModel} {p : String} {h : Hw}
    (hfaults : (M.decl p).faults = none) (k : Nat) (pt : Option Nat) :
    (M.decl p).faults = some (k, pt) → FaultsMasked (M.execsA p h) (M.decl p).outside k pt := by
  intro hf
  rw [hfaults] at hf
  cases hf

/-- The masked-faults leg for `p_det` is vacuous: it declares none. -/
theorem k3m1_p_det_faultsMasked {M : CodeModel} {h : Hw} (k : Nat) (pt : Option Nat) :
    (M.decl p_det).faults = some (k, pt) →
      FaultsMasked (M.execsA p_det h) (M.decl p_det).outside k pt :=
  f1_faultsMasked_vacuous pDet_faults_none k pt

/-- The masked-faults leg for `p_share` is vacuous: it declares none. -/
theorem k3m1_p_share_faultsMasked {M : CodeModel} {h : Hw} (k : Nat) (pt : Option Nat) :
    (M.decl p_share).faults = some (k, pt) →
      FaultsMasked (M.execsA p_share h) (M.decl p_share).outside k pt :=
  f1_faultsMasked_vacuous pShare_faults_none k pt

/-- The masked-faults leg for `p_secret` is vacuous: it declares none. -/
theorem k3m1_p_secret_faultsMasked {M : CodeModel} {h : Hw} (k : Nat) (pt : Option Nat) :
    (M.decl p_secret).faults = some (k, pt) →
      FaultsMasked (M.execsA p_secret h) (M.decl p_secret).outside k pt :=
  f1_faultsMasked_vacuous pSecret_faults_none k pt

/-- The masked-faults leg for `p_blind` is vacuous: it declares none. -/
theorem k3m1_p_blind_faultsMasked {M : CodeModel} {h : Hw} (k : Nat) (pt : Option Nat) :
    (M.decl p_blind).faults = some (k, pt) →
      FaultsMasked (M.execsA p_blind h) (M.decl p_blind).outside k pt :=
  f1_faultsMasked_vacuous pBlind_faults_none k pt

/-- Non-vacuity witness: some accepted program declares determinism, under fault-free
    hardware satisfying its rows (`p_det`). -/
theorem k3m1_nv_deterministic {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    (hacc : M.accepts p_det) :
    ∃ p h, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).deterministic = true ∧
      h.cpuFaults = false := by
  obtain ⟨h, hrows, -, hc⟩ := pDet_rowsHold_witness hE
  exact ⟨p_det, h, hacc, hrows, pDet_decl, hc⟩

end Gabbro.Core.Goal.M1.FamA
