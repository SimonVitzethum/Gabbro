module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.Counter
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.Bridge

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The vacuous probabilistic legs at `p_spawnjoin` and `p_preempt` (assignment K3-W6): neither
  program declares determinism, a fault envelope, a random question, an ending, an expectation,
  a privacy or guessing bound, or a share, so the probabilistic guarantees, determinism, shares
  and masked faults over A and B are all vacuous from the declaration fields alone. These hold
  at `p_preempt` despite the failure of `AGuarantees` there (see `Counter.lean`): they quantify
  over the declared bounds, of which there are none.
-/

/-- The declarations of `p_spawnjoin` the probabilistic legs read. -/
theorem sj_decl_prob {M : CodeModel} : (M.decl p_spawnjoin).deterministic = false ∧
    (M.decl p_spawnjoin).faults = none ∧
    (∀ q, (M.decl p_spawnjoin).random q = []) ∧ (M.decl p_spawnjoin).ends = [] ∧
    (∀ c, (M.decl p_spawnjoin).terminates c = false) ∧
    (∀ c, (M.decl p_spawnjoin).expected c = none) ∧
    (∀ q, (M.decl p_spawnjoin).privacy q = none) ∧
    (∀ q, (M.decl p_spawnjoin).guess q = none) ∧
    (∀ d, (M.decl p_spawnjoin).share d = none) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hdet, hfaults, hrandom, hends, hterm, hexp, hpriv, hguess,
    -, hshare, -, -, -, -, -, -⟩ := pSpawnJoin_declAt
  exact ⟨hdet, hfaults, hrandom, hends, hterm, hexp, hpriv, hguess, hshare⟩

/-- The declarations of `p_preempt` the probabilistic legs read. -/
theorem pm_decl_prob {M : CodeModel} : (M.decl p_preempt).deterministic = false ∧
    (M.decl p_preempt).faults = none ∧
    (∀ q, (M.decl p_preempt).random q = []) ∧ (M.decl p_preempt).ends = [] ∧
    (∀ c, (M.decl p_preempt).terminates c = false) ∧
    (∀ c, (M.decl p_preempt).expected c = none) ∧
    (∀ q, (M.decl p_preempt).privacy q = none) ∧
    (∀ q, (M.decl p_preempt).guess q = none) ∧
    (∀ d, (M.decl p_preempt).share d = none) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hdet, hfaults, hrandom, hends, hterm, hexp, hpriv, hguess,
    -, hshare, -, -, -, -, -, -⟩ := pPreempt_declAt
  exact ⟨hdet, hfaults, hrandom, hends, hterm, hexp, hpriv, hguess, hshare⟩

/-- The probabilistic guarantees of `p_spawnjoin` over A are vacuous. -/
theorem k3m1_spawnjoin_probGuarantees {M : CodeModel} {h : Hw} (ℓ : Nat) :
    ProbGuarantees (M.code p_spawnjoin) (M.decl p_spawnjoin) h (M.init p_spawnjoin) ℓ := by
  obtain ⟨-, -, hrandom, hends, hterm, hexp, hpriv, hguess, -⟩ := sj_decl_prob (M := M)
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

/-- The probabilistic guarantees of `p_preempt` over A are vacuous. -/
theorem k3m1_preempt_probGuarantees {M : CodeModel} {h : Hw} (ℓ : Nat) :
    ProbGuarantees (M.code p_preempt) (M.decl p_preempt) h (M.init p_preempt) ℓ := by
  obtain ⟨-, -, hrandom, hends, hterm, hexp, hpriv, hguess, -⟩ := pm_decl_prob (M := M)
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

/-- The probabilistic guarantees of `p_spawnjoin` over B are vacuous. -/
theorem k3m1_spawnjoin_probGuaranteesB {M : CodeModel} {h : Hw} (ℓ : Nat) :
    ProbGuaranteesB (M.execsB p_spawnjoin h) (M.decl p_spawnjoin) h.outsideTouches h.wall
      h.isolated h.freshRandom ℓ (M.initDom p_spawnjoin) := by
  obtain ⟨-, -, hrandom, hends, hterm, hexp, hpriv, hguess, -⟩ := sj_decl_prob (M := M)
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

/-- The probabilistic guarantees of `p_preempt` over B are vacuous. -/
theorem k3m1_preempt_probGuaranteesB {M : CodeModel} {h : Hw} (ℓ : Nat) :
    ProbGuaranteesB (M.execsB p_preempt h) (M.decl p_preempt) h.outsideTouches h.wall
      h.isolated h.freshRandom ℓ (M.initDom p_preempt) := by
  obtain ⟨-, -, hrandom, hends, hterm, hexp, hpriv, hguess, -⟩ := pm_decl_prob (M := M)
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

/-- Determinism over A at `p_spawnjoin` is vacuous: it declares none. -/
theorem k3m1_spawnjoin_deterministic {M : CodeModel} {h : Hw} :
    (M.decl p_spawnjoin).deterministic = true →
      DeterministicRuns (M.execsA p_spawnjoin h) (M.decl p_spawnjoin).outside := by
  intro hdet
  rw [sj_decl_prob.1] at hdet
  cases hdet

/-- Determinism over B at `p_spawnjoin` is vacuous: it declares none. -/
theorem k3m1_spawnjoin_deterministicB {M : CodeModel} {h : Hw} :
    (M.decl p_spawnjoin).deterministic = true →
      DeterministicRuns (M.execsB p_spawnjoin h) (M.decl p_spawnjoin).outside := by
  intro hdet
  rw [sj_decl_prob.1] at hdet
  cases hdet

/-- Determinism over A at `p_preempt` is vacuous: it declares none. -/
theorem k3m1_preempt_deterministic {M : CodeModel} {h : Hw} :
    (M.decl p_preempt).deterministic = true →
      DeterministicRuns (M.execsA p_preempt h) (M.decl p_preempt).outside := by
  intro hdet
  rw [pm_decl_prob.1] at hdet
  cases hdet

/-- Determinism over B at `p_preempt` is vacuous: it declares none. -/
theorem k3m1_preempt_deterministicB {M : CodeModel} {h : Hw} :
    (M.decl p_preempt).deterministic = true →
      DeterministicRuns (M.execsB p_preempt h) (M.decl p_preempt).outside := by
  intro hdet
  rw [pm_decl_prob.1] at hdet
  cases hdet

/-- Shares over A at `p_spawnjoin` are vacuous: it declares none. -/
theorem k3m1_spawnjoin_shares {M : CodeModel} {h : Hw} :
    SharesKept (M.code p_spawnjoin) (M.decl p_spawnjoin) h (M.init p_spawnjoin)
      (deviceCtx p_spawnjoin) := by
  obtain ⟨-, -, -, -, -, -, -, -, hshare⟩ := sj_decl_prob (M := M)
  refine ⟨?_, ?_⟩
  · intro es u c n _ _ _ _ _ hsh _
    have hnone := hshare (u.ref.dom c)
    rw [hnone] at hsh
    cases hsh
  · intro k state label _ _ _ _ _ i c n _ _ _ _ hsh _
    have hnone := hshare ((state i).ref.dom c)
    rw [hnone] at hsh
    cases hsh

/-- Shares over A at `p_preempt` are vacuous: it declares none. -/
theorem k3m1_preempt_shares {M : CodeModel} {h : Hw} :
    SharesKept (M.code p_preempt) (M.decl p_preempt) h (M.init p_preempt)
      (deviceCtx p_preempt) := by
  obtain ⟨-, -, -, -, -, -, -, -, hshare⟩ := pm_decl_prob (M := M)
  refine ⟨?_, ?_⟩
  · intro es u c n _ _ _ _ _ hsh _
    have hnone := hshare (u.ref.dom c)
    rw [hnone] at hsh
    cases hsh
  · intro k state label _ _ _ _ _ i c n _ _ _ _ hsh _
    have hnone := hshare ((state i).ref.dom c)
    rw [hnone] at hsh
    cases hsh

/-- Shares over B at `p_spawnjoin` are vacuous: it declares none. -/
theorem k3m1_spawnjoin_sharesB {M : CodeModel} {h : Hw} :
    SharesKeptB (M.execsB p_spawnjoin h) (M.code p_spawnjoin) h
      (fun c => (M.decl p_spawnjoin).outside c || deviceCtx p_spawnjoin c)
      (deviceCtx p_spawnjoin) (M.decl p_spawnjoin).share := by
  obtain ⟨-, -, -, -, -, -, -, -, hshare⟩ := sj_decl_prob (M := M)
  refine ⟨?_, ?_⟩
  · intro x _ c d n _ hsh _ _ _ _ _ _ _
    have hnone := hshare d
    rw [hnone] at hsh
    cases hsh
  · intro b xs _ _ _ _ _ k c d n _ hsh _ _ _
    have hnone := hshare d
    rw [hnone] at hsh
    cases hsh

/-- Shares over B at `p_preempt` are vacuous: it declares none. -/
theorem k3m1_preempt_sharesB {M : CodeModel} {h : Hw} :
    SharesKeptB (M.execsB p_preempt h) (M.code p_preempt) h
      (fun c => (M.decl p_preempt).outside c || deviceCtx p_preempt c)
      (deviceCtx p_preempt) (M.decl p_preempt).share := by
  obtain ⟨-, -, -, -, -, -, -, -, hshare⟩ := pm_decl_prob (M := M)
  refine ⟨?_, ?_⟩
  · intro x _ c d n _ hsh _ _ _ _ _ _ _
    have hnone := hshare d
    rw [hnone] at hsh
    cases hsh
  · intro b xs _ _ _ _ _ k c d n _ hsh _ _ _
    have hnone := hshare d
    rw [hnone] at hsh
    cases hsh

/-- Masked faults over A at `p_spawnjoin` are vacuous: it declares none. -/
theorem k3m1_spawnjoin_faultsMasked {M : CodeModel} {h : Hw} (k : Nat) (pt : Option Nat) :
    (M.decl p_spawnjoin).faults = some (k, pt) →
      FaultsMasked (M.execsA p_spawnjoin h) (M.decl p_spawnjoin).outside k pt := by
  intro hf
  rw [sj_decl_prob.2.1] at hf
  cases hf

/-- Masked faults over B at `p_spawnjoin` are vacuous: it declares none. -/
theorem k3m1_spawnjoin_faultsMaskedB {M : CodeModel} {h : Hw} (k : Nat) (pt : Option Nat) :
    (M.decl p_spawnjoin).faults = some (k, pt) →
      FaultsMasked (M.execsB p_spawnjoin h) (M.decl p_spawnjoin).outside k pt := by
  intro hf
  rw [sj_decl_prob.2.1] at hf
  cases hf

/-- Masked faults over A at `p_preempt` are vacuous: it declares none. -/
theorem k3m1_preempt_faultsMasked {M : CodeModel} {h : Hw} (k : Nat) (pt : Option Nat) :
    (M.decl p_preempt).faults = some (k, pt) →
      FaultsMasked (M.execsA p_preempt h) (M.decl p_preempt).outside k pt := by
  intro hf
  rw [pm_decl_prob.2.1] at hf
  cases hf

/-- Masked faults over B at `p_preempt` are vacuous: it declares none. -/
theorem k3m1_preempt_faultsMaskedB {M : CodeModel} {h : Hw} (k : Nat) (pt : Option Nat) :
    (M.decl p_preempt).faults = some (k, pt) →
      FaultsMasked (M.execsB p_preempt h) (M.decl p_preempt).outside k pt := by
  intro hf
  rw [pm_decl_prob.2.1] at hf
  cases hf

end Gabbro.Core.Goal.M1
