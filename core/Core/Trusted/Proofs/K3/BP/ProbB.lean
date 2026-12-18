module

public import Core.Trusted.Proofs.K3.B.BridgeB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The probabilistic legs over machine B for `p0` (assignment K3-B4), apart from probabilistic
  noninterference: the declared probabilistic bounds, determinism, shares and masked faults of
  `p0` are vacuous over B exactly as over A, since `p0` declares none of them.
-/

/-- The declarations of `p0` the probabilistic legs over B read: no determinism, no faults, no
    random question, no ending, expecting, privacy or guessing bound, and no share. -/
theorem p0_decl_probB : (M0.decl p0).deterministic = false ∧ (M0.decl p0).faults = none ∧
    (∀ q, (M0.decl p0).random q = []) ∧ (M0.decl p0).ends = [] ∧
    (∀ c, (M0.decl p0).terminates c = false) ∧ (∀ c, (M0.decl p0).expected c = none) ∧
    (∀ q, (M0.decl p0).privacy q = none) ∧ (∀ q, (M0.decl p0).guess q = none) ∧
    (∀ d, (M0.decl p0).share d = none) := by
  obtain ⟨-, -, -, -, hdet, hfaults, hrandom, hends, hterm, hexp, hpriv, hguess, -, -, -,
    hshare, -⟩ := p0_decl
  exact ⟨hdet, hfaults, hrandom, hends, hterm, hexp, hpriv, hguess, hshare⟩

/-- The probabilistic guarantees of `p0` over B are vacuous: it declares no bound. -/
theorem k3_probGuaranteesB {h : Hw} (ℓ : Nat) :
    ProbGuaranteesB (M0.execsB p0 h) (M0.decl p0) h.outsideTouches h.wall h.isolated h.freshRandom ℓ
      (M0.initDom p0) := by
  obtain ⟨-, -, hrandom, hends, hterm, hexp, hpriv, hguess, -⟩ := p0_decl_probB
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

/-- Determinism over B for `p0` is vacuous: it declares none. -/
theorem k3_deterministicB {h : Hw} :
    (M0.decl p0).deterministic = true →
      DeterministicRuns (M0.execsB p0 h) (M0.decl p0).outside := by
  intro hdet
  rw [p0_decl_probB.1] at hdet
  cases hdet

/-- Shares over B for `p0` are vacuous: it declares none. -/
theorem k3_sharesB {h : Hw} :
    SharesKeptB (M0.execsB p0 h) (M0.code p0) h
      (fun c => (M0.decl p0).outside c || deviceCtx p0 c) (deviceCtx p0) (M0.decl p0).share := by
  obtain ⟨-, -, -, -, -, -, -, -, hshare⟩ := p0_decl_probB
  refine ⟨?_, ?_⟩
  · intro x _ c d n _ hsh _ _ _ _ _ _ _
    have hnone := hshare d
    rw [hnone] at hsh
    cases hsh
  · intro b xs _ _ _ _ _ k c d n _ hsh _ _ _
    have hnone := hshare d
    rw [hnone] at hsh
    cases hsh

/-- Masked faults over B for `p0` are vacuous: it declares none. -/
theorem k3_faultsMaskedB {h : Hw} (k : Nat) (pt : Option Nat) :
    (M0.decl p0).faults = some (k, pt) →
      FaultsMasked (M0.execsB p0 h) (M0.decl p0).outside k pt := by
  intro hf
  rw [p0_decl_probB.2.1] at hf
  cases hf

end Gabbro.Core.Goal
