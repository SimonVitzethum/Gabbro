module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.GenSecureProbA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The B conjoints of the vacuous legs for the generalised session body
  (assignment K3-W5 r4): determinism, masked faults, shares and the
  probabilistic guarantees over B are vacuous, as over A, because the
  declaration defaults are empty. The remaining B conjoints
  (`BGuarantees`, `Secure` over `execsB`, `ProgressesB`) need a
  classification of B-machine steps of the body, which is open work.
-/

/-- The probabilistic guarantees over B for the generalised session body are
    vacuous: it declares no bound. -/
theorem k3m1_sessGenFam_probGuaranteesB {M : CodeModel} {txt : String}
    {outFirst : Bool} (F : SessGenFacts outFirst M txt) {h : Hw} (ℓ : Nat) :
    ProbGuaranteesB (M.execsB txt h) (M.decl txt) h.outsideTouches h.wall
      h.isolated h.freshRandom ℓ (M.initDom txt) := by
  refine ⟨?_, ?_⟩
  · intro q ws hws hne
    rw [F.randomF q] at hws
    subst hws
    exact (hne rfl).elim
  · intro A _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro c n p r hmem
      rw [F.endsF] at hmem
      cases hmem
    · intro c ht
      rw [F.terminatesF c] at ht
      cases ht
    · intro c b hexp'
      rw [F.expectedF c] at hexp'
      cases hexp'
    · intro q p r A' hpriv'
      rw [F.privacyF q] at hpriv'
      cases hpriv'
    · intro q p r b hguess' _
      rw [F.guessF q] at hguess'
      cases hguess'

/-- Determinism over B for the generalised session body is vacuous: it
    declares none. -/
theorem k3m1_sessGenFam_deterministicB {M : CodeModel} {txt : String}
    {outFirst : Bool} (F : SessGenFacts outFirst M txt) {h : Hw} :
    (M.decl txt).deterministic = true →
      DeterministicRuns (M.execsB txt h) (M.decl txt).outside := by
  intro hdet
  rw [F.deterministicF] at hdet
  cases hdet

/-- Shares over B for the generalised session body are vacuous: it declares
    none. -/
theorem k3m1_sessGenFam_sharesB {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt) {h : Hw} :
    SharesKeptB (M.execsB txt h) (M.code txt) h
      (fun c => (M.decl txt).outside c || deviceCtx txt c) (deviceCtx txt)
      (M.decl txt).share := by
  refine ⟨?_, ?_⟩
  · intro x _ c d n _ hsh _ _ _ _ _ _ _ _
    rw [F.shareF d] at hsh
    cases hsh
  · intro b xs _ _ _ _ _ k c d n _ hsh _ _ _
    rw [F.shareF d] at hsh
    cases hsh

/-- Masked faults over B for the generalised session body are vacuous: it
    declares none. -/
theorem k3m1_sessGenFam_faultsMaskedB {M : CodeModel} {txt : String}
    {outFirst : Bool} (F : SessGenFacts outFirst M txt) {h : Hw} (k : Nat)
    (pt : Option Nat) :
    (M.decl txt).faults = some (k, pt) →
      FaultsMasked (M.execsB txt h) (M.decl txt).outside k pt := by
  intro hf
  rw [F.faultsF] at hf
  cases hf

/-- The probabilistic guarantees over B at `p_sessC`, for a model elaborating
    by `elaborateText`. -/
theorem k3m1_sessC_probGuaranteesB {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_sessC h → h.cpuFaults = false → ∀ ℓ,
    ProbGuaranteesB (M.execsB p_sessC h) (M.decl p_sessC) h.outsideTouches h.wall
      h.isolated h.freshRandom ℓ (M.initDom p_sessC) :=
  fun h _ _ ℓ => k3m1_sessGenFam_probGuaranteesB (sessGenFacts_p_sessC hE) ℓ

/-- Determinism over B at `p_sessC` is vacuous. -/
theorem k3m1_sessC_deterministicB {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_sessC h → (M.decl p_sessC).deterministic = true →
      h.cpuFaults = false →
      DeterministicRuns (M.execsB p_sessC h) (M.decl p_sessC).outside :=
  fun h _ hdet _ => k3m1_sessGenFam_deterministicB (sessGenFacts_p_sessC hE) hdet

/-- Shares over B at `p_sessC` are vacuous. -/
theorem k3m1_sessC_sharesB {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_sessC h →
    SharesKeptB (M.execsB p_sessC h) (M.code p_sessC) h
      (fun c => (M.decl p_sessC).outside c || deviceCtx p_sessC c) (deviceCtx p_sessC)
      (M.decl p_sessC).share :=
  fun h _ => k3m1_sessGenFam_sharesB (sessGenFacts_p_sessC hE)

/-- Masked faults over B at `p_sessC` are vacuous. -/
theorem k3m1_sessC_faultsMaskedB {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_sessC h → ∀ (k : Nat) (pt : Option Nat),
      (M.decl p_sessC).faults = some (k, pt) →
      FaultsMasked (M.execsB p_sessC h) (M.decl p_sessC).outside k pt :=
  fun h _ k pt hf =>
    k3m1_sessGenFam_faultsMaskedB (sessGenFacts_p_sessC hE) k pt hf

end Gabbro.Core.Goal.M1.Session2
