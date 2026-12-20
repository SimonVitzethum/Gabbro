module

public import Core.Trusted.Proofs.K3.M1.F1.FamA.ProbGoal
public import Core.Trusted.Proofs.Code.FairRuns

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The probabilistic guarantees and the vacuous deterministic, shares and masked-faults legs
  over machine A for the F1 family (assignment K3-W1a): no F1 program declares a random
  question or a probabilistic bound, so `ProbGuarantees` is vacuous for all five; likewise
  determinism is declared by `p_det` alone, a share by `p_share` alone and faults by
  `p_fault` alone, so the corresponding legs are vacuous for the other four programs.  Of
  the three non-vacuous legs, `p_share` shares is in `ProgressA`, `p_fault` masked faults
  and `p_det` determinism in `ProbGoal`.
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

/-- Every state of the scheduled run at F1 keeps the invariant. -/
theorem f1_fairSched_inv {M : CodeModel} {p : String} {K Ls Ch : Nat}
    (hF : F1Facts (M.code p) (M.decl p) K Ls Ch)
    (hu0 : F1Inv (M.decl p) K (M.init p))
    {h : Hw} (hc : h.cpuFaults = false) :
    ∀ n, F1Inv (M.decl p) K (fairSched (M.code p) (M.decl p) h (M.init p) n).1 := by
  intro n
  induction n with
  | zero => exact hu0
  | succ n ih =>
    rcases (fairSched_ok (M.code p) (M.decl p) h (M.init p) n).1 with hstep | ⟨-, hstate⟩
    · exact (cstep_f1_class hF.cases hF.entry hF.outside hc ih hstep).1
    · rw [hstate]
      exact ih

/-- Non-vacuity witness: a fair infinite run of an accepted F1 program, eventually free of
    faults, glitches and crashes, with context `0` started and unended (`p_det`). -/
theorem k3m1_nv_fairRun {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    (hacc : M.accepts p_det) :
    ∃ p h state label n c, M.accepts p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧ h.crashes = false ∧
      (∃ N, ∀ m, N ≤ m → (∀ l v, label m ≠ some (.env (.fault l v))) ∧
        (∀ c pc r v cap, label m ≠ some (.glitch c pc r v cap)) ∧
        label m ≠ some (.env .crash)) ∧
      IsInfRun (M.code p) (M.decl p) h (M.init p) state label ∧
      FairRun (M.code p) (M.decl p) h state label ∧
      (state n).ref.started c = true ∧ (M.decl p).outside c = false ∧
      deviceCtx p c = false ∧ (state n).ref.ended c = false := by
  obtain ⟨h, hplat, hf, hcpu, hcrash, hb, h5, h15, h7, h18, -⟩ := f1_hw_witness false false
  have hrows : M.rowsHold p_det h := by
    refine ⟨?_, hplat, ?_⟩
    · intro i hi
      rw [pDet_rowsOf hE] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact h7
      · show h.faults = false
        exact hf
      · exact h18
    · rw [hb, f1_blind_false_of_os_zero pDet_text.2.2.1]
  obtain ⟨state, label, hinf, hfair, hkind⟩ :=
    fairRun_exists (M.code p_det) (M.decl p_det) h (M.init p_det)
  have hu0 : F1Inv (M.decl p_det) 4 (M.init p_det) :=
    f1Inv_init (f1Facts_mk hE pDet_devices pDet_instr pDet_entry pDet_declFacts.1).entry
      pDet_domains pDet_text.2.2.2.2
  refine ⟨p_det, h, state, label, 0, 0, hacc, hrows, hf, hcpu, hcrash, ⟨0, ?_⟩, hinf, hfair,
    ?_, ?_, ?_, ?_⟩
  · intro m _
    refine ⟨?_, ?_, ?_⟩
    · intro l v hcontra
      rcases hkind m with hm | ⟨c, r, vv, d, cell, w, rd, hm⟩ | ⟨ld, hm⟩
      · rw [hm] at hcontra
        cases hcontra
      · rw [hm] at hcontra
        simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hcontra
      · rw [hm] at hcontra
        simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hcontra
    · intro c pc r v cap hcontra
      rcases hkind m with hm | ⟨c', r', vv, d, cell, w, rd, hm⟩ | ⟨ld, hm⟩
      · rw [hm] at hcontra
        cases hcontra
      · rw [hm] at hcontra
        simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hcontra
      · rw [hm] at hcontra
        simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hcontra
    · intro hcontra
      rcases hkind m with hm | ⟨c, r, vv, d, cell, w, rd, hm⟩ | ⟨ld, hm⟩
      · rw [hm] at hcontra
        cases hcontra
      · rw [hm] at hcontra
        simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hcontra
      · rw [hm] at hcontra
        simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hcontra
  · rw [hinf.1]
    exact (hu0.1.1 0).trans rfl
  · exact pDet_declFacts.1 0
  · simp only [deviceCtx, pDet_devices, List.any_nil]
  · rw [hinf.1]
    exact hu0.1.2.1 0

/-- Non-vacuity witness: a boundedly fair infinite run of `p_share`, whose context `0` is
    started, unended and shares domain `0` with budget `3`. -/
theorem k3m1_nv_boundedFair {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    (hacc : M.accepts p_share) :
    ∃ p h k state label i c n, M.accepts p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.crashes = false ∧ h.cpuFaults = false ∧
      IsInfRun (M.code p) (M.decl p) h (M.init p) state label ∧ 0 < k ∧
      BoundedFairRun (M.code p) (M.decl p) h k state label ∧
      (∃ N', ∀ m, N' ≤ m → label m ≠ some (.env .crash)) ∧
      (∃ N, ∀ m, N ≤ m → (∀ l v, label m ≠ some (.env (.fault l v))) ∧
        ∀ c pc r v cap, label m ≠ some (.glitch c pc r v cap)) ∧
      (state i).ref.started c = true ∧ (M.decl p).outside c = false ∧
      deviceCtx p c = false ∧ (state i).ref.ended c = false ∧
      (M.decl p).share ((state i).ref.dom c) = some n ∧ 0 < n := by
  obtain ⟨h, hplat, hf, hcpu, hcrash, hb, h5, h15, h7, h18, -⟩ := f1_hw_witness false false
  have hrows : M.rowsHold p_share h := by
    refine ⟨?_, hplat, ?_⟩
    · intro i hi
      rw [pShare_rowsOf hE] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact h7
      · show h.faults = false
        exact hf
      · exact h18
    · rw [hb, f1_blind_false_of_os_zero pShare_text.2.2.1]
  have hF : F1Facts (M.code p_share) (M.decl p_share) 4 0 0 :=
    f1Facts_mk hE pShare_devices pShare_instr pShare_entry pShare_declFacts.1
  have hu0 : F1Inv (M.decl p_share) 4 (M.init p_share) :=
    f1Inv_init hF.entry pShare_domains pShare_text.2.2.2.2
  have hbounded : BoundedFairRun (M.code p_share) (M.decl p_share) h 1
      (fun n => (fairSched (M.code p_share) (M.decl p_share) h (M.init p_share) n).1)
      (fairLabel (M.code p_share) (M.decl p_share) h (M.init p_share)) := by
    intro _ n c hen
    have hinv_n := f1_fairSched_inv hF hu0 hcpu n
    have hen0 := hen n (Nat.le_refl n) (by omega)
    obtain ⟨r, v, d, cell, w, rd, t, hstepc⟩ := hen0
    obtain ⟨hc0, -⟩ := f1_act_form hF hcpu hinv_n hstepc rfl
    subst hc0
    refine ⟨n, Nat.le_refl n, by omega, ?_⟩
    rcases fairSched_last_step (M.code p_share) (M.decl p_share) h (M.init p_share) n with
      ⟨c', r', v', d', cell', w', rd', hl, -, -⟩ | ⟨hno, -⟩ | ⟨l, hl, -, c, via, ev, hmem, -, -⟩
    · have hstepn := (fairSched_ok (M.code p_share) (M.decl p_share) h (M.init p_share) n).1
      rw [hl] at hstepn
      rcases hstepn with hstepn | ⟨hcontra, -⟩
      · obtain ⟨hc'0, -⟩ := f1_act_form hF hcpu hinv_n hstepn rfl
        subst hc'0
        exact ⟨r', v', d', cell', w', rd', hl⟩
      · cases hcontra
    · exact (hno 0 (f1_enabled_zero hF hcpu hinv_n)).elim
    · rw [hinv_n.1.2.2.2.2.2.2.2.2.2.2.2.1] at hmem
      cases hmem
  refine ⟨p_share, h, 1,
    fun n => (fairSched (M.code p_share) (M.decl p_share) h (M.init p_share) n).1,
    fairLabel (M.code p_share) (M.decl p_share) h (M.init p_share), 0, 0, 3,
    hacc, hrows, hf, hcrash, hcpu,
    ⟨rfl, fun n => (fairSched_ok (M.code p_share) (M.decl p_share) h (M.init p_share) n).1⟩,
    by omega, hbounded, ⟨0, ?_⟩, ⟨0, ?_⟩, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · intro m _ hcontra
    rcases fairLabel_kind (M.code p_share) (M.decl p_share) h (M.init p_share) m with
      hm | ⟨c, r, vv, d, cell, w, rd, hm⟩ | ⟨ld, hm⟩
    · rw [hm] at hcontra
      cases hcontra
    · rw [hm] at hcontra
      simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hcontra
    · rw [hm] at hcontra
      simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hcontra
  · intro m _
    constructor
    · intro l v hcontra
      rcases fairLabel_kind (M.code p_share) (M.decl p_share) h (M.init p_share) m with
        hm | ⟨c, r, vv, d, cell, w, rd, hm⟩ | ⟨ld, hm⟩
      · rw [hm] at hcontra
        cases hcontra
      · rw [hm] at hcontra
        simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hcontra
      · rw [hm] at hcontra
        simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hcontra
    · intro c pc r v cap hcontra
      rcases fairLabel_kind (M.code p_share) (M.decl p_share) h (M.init p_share) m with
        hm | ⟨c', r', vv, d, cell, w, rd, hm⟩ | ⟨ld, hm⟩
      · rw [hm] at hcontra
        cases hcontra
      · rw [hm] at hcontra
        simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hcontra
      · rw [hm] at hcontra
        simp only [Option.some.injEq, CEv.env.injEq, reduceCtorEq] at hcontra
  · exact (hu0.1.1 0).trans rfl
  · exact pShare_declFacts.1 0
  · simp only [deviceCtx, pShare_devices, List.any_nil]
  · exact hu0.1.2.1 0
  · have hdom0 : ((fairSched (M.code p_share) (M.decl p_share) h (M.init p_share) 0).1).ref.dom 0 =
        0 := hu0.1.2.2.1 0
    rw [hdom0]
    exact pShare_decl.1

/-- Non-vacuity witness: an execution of `p_fault` under faulting hardware with one memory
    fault, at most the declared one fault. -/
theorem k3m1_nv_faults {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    (hacc : M.accepts p_fault) :
    ∃ p h k pt, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).faults = some (k, pt) ∧
      h.faults = true ∧ 0 < k ∧
      ∃ x, M.execsA p h x ∧ x.FaultsAtMost k ∧ ∃ i l v, x.event i = some (.fault l v) := by
  have hF : F1Facts (M.code p_fault) (M.decl p_fault) 3 0 0 :=
    f1Facts_mk hE pFault_devices pFault_instr pFault_entry pFault_declFacts.1
  have hu0 : F1Inv (M.decl p_fault) 3 (M.init p_fault) :=
    f1Inv_init hF.entry pFault_domains pFault_text.2.2.2.2
  obtain ⟨h, hrows, hftrue, hcpu⟩ := pFault_rowsHold_witness hE
  have hpayload : (0 : Nat) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (by decide : (0 : Nat) < 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by decide))
  have hstep : CStep (M.code p_fault) (M.decl p_fault) h (M.init p_fault)
      (some (.env (.fault 0 0)))
      ⟨(Step.fault 0 0).apply (M.init p_fault).ref,
        afterOutside (M.code p_fault) (.fault 0 0) (M.init p_fault).ctl,
        (M.init p_fault).uarch, (M.init p_fault).timeline⟩ :=
    CStep.env ⟨hftrue, hpayload⟩
  refine ⟨p_fault, h, 1, none, hacc, hrows, pFault_decl, hftrue, by omega,
    M.readOf p_fault [(some (.env (.fault 0 0)),
      ⟨(Step.fault 0 0).apply (M.init p_fault).ref,
        afterOutside (M.code p_fault) (.fault 0 0) (M.init p_fault).ctl,
        (M.init p_fault).uarch, (M.init p_fault).timeline⟩)], ?_, ?_, ⟨0, 0, 0, rfl⟩⟩
  · exact ⟨[some (.env (.fault 0 0))],
      ⟨(Step.fault 0 0).apply (M.init p_fault).ref,
        afterOutside (M.code p_fault) (.fault 0 0) (M.init p_fault).ctl,
        (M.init p_fault).uarch, (M.init p_fault).timeline⟩,
      ReachesBy.cons _ hstep (ReachesBy.refl _), rfl⟩
  · refine ⟨[0], by exact Nat.le_refl 1, ?_⟩
    intro i l v hev
    have hevlist : ∀ i, (M.readOf p_fault
        [(some (.env (.fault 0 0)),
          ⟨(Step.fault 0 0).apply (M.init p_fault).ref,
            afterOutside (M.code p_fault) (.fault 0 0) (M.init p_fault).ctl,
            (M.init p_fault).uarch, (M.init p_fault).timeline⟩)]).event i =
        ([.fault 0 0] : List Ev)[i]? := fun i => rfl
    rw [hevlist i] at hev
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hev
      obtain ⟨rfl, -⟩ := hev
      exact List.mem_singleton.mpr rfl
    | succ i =>
      simp only [List.getElem?_cons_succ, List.getElem?_nil] at hev
      cases hev

end Gabbro.Core.Goal.M1.FamA
