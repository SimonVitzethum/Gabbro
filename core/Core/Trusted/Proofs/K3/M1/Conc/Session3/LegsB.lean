module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.RunsB
public import Core.Trusted.Proofs.K3.M1.Conc.Session3.RunsBClass

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The B legs of the session body that are secret-free or vacuous (assignment
  K3-W5b, task 3): every receipt carries label `0` and no access occurs, so
  every execution is secret-free at every level and the identity execution
  matches (`SecureB`); the body declares no random question, ending,
  termination, expectation, privacy or guessing bound, no determinism, no
  share and no faults, so the probabilistic guarantees, determinism, shares
  and masked faults over B are vacuous. `BGuarantees` is in `GuaranteesB.lean`.
-/

/-- Every execution of the session body is secret-free at every level. -/
theorem sess_execsB_secretsZero {M : CodeModel} {txt : String} {base : Nat} (F : SessFacts M txt base)
    {h : Hw} (hc : h.cpuFaults = false) (ℓ : Nat) {x : Execution}
    (hx : M.execsB txt h x) : x.SecretsZero (M.decl txt).outside (M.decl txt).clearance ℓ := by
  have hform : ∀ i e, x.event i = some e → SessBEventForm base e :=
    sess_b_class F hc hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c m hev hnot
    rcases hform i _ hev with heq | ⟨v, heq, -⟩ | ⟨d, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m2, heq, hl, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
      refine (hnot ?_).elim
      rw [hl]
      simp only [Flows, Nat.zero_and]
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
  · intro i hh e a d hev _ _ _
    rcases hform i _ hev with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · intro i c b sz g o l k pu du ly shp hev hout _
    rcases hform i _ hev with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · intro i c d hh a shp hev hout _ _
    rcases hform i _ hev with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · intro i c d hh shp hev hout _
    rcases hform i _ hev with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l0, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq

/-- Secrecy over B for the session body, by the identity pairing. -/
theorem k3m1_sessFam_secureB {M : CodeModel} {txt : String} {base : Nat} (F : SessFacts M txt base)
    {h : Hw} (hc : h.cpuFaults = false) (ℓ : Nat) :
    M.Secure txt h ℓ (M.execsB txt h) := by
  intro x hx
  refine ⟨x, hx, sess_execsB_secretsZero F hc ℓ hx, (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))), rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro z hz hext
    exact ⟨z, hz, hext, sess_execsB_secretsZero F hc ℓ hz, (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))), rfl, rfl, rfl, rfl, rfl⟩
  · intro z' hz' hext
    exact ⟨z', hz', hext, (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))), rfl, rfl, rfl, rfl, rfl⟩

/-- Secrecy over B at `p_sessA`. -/
theorem k3m1_sessA_secureB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hr : M.rowsHold p_sessA h) (ℓ : Nat) :
    M.Secure p_sessA h ℓ (M.execsB p_sessA h) :=
  k3m1_sessFam_secureB (sessFacts_p_sessA hE)
    (pSessA_rowsHold_faultfree hE hr).2 ℓ

/-- Secrecy over B at `p_sessB`. -/
theorem k3m1_sessB_secureB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hr : M.rowsHold p_sessB h) (ℓ : Nat) :
    M.Secure p_sessB h ℓ (M.execsB p_sessB h) :=
  k3m1_sessFam_secureB (sessFacts_p_sessB hE)
    (pSessB_rowsHold_faultfree hE hr).2 ℓ

/-- The probabilistic guarantees over B of the session body are vacuous. -/
theorem k3m1_sessFam_probGuaranteesB {M : CodeModel} {txt : String} {base : Nat}
    (F : SessFacts M txt base) {h : Hw} (ℓ : Nat) :
    ProbGuaranteesB (M.execsB txt h) (M.decl txt) h.outsideTouches h.wall h.isolated h.freshRandom ℓ
      (M.initDom txt) := by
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
    · intro q p r b hguess'
      rw [F.guessF q] at hguess'
      cases hguess'

/-- The `ProbGuaranteesB` leg at `p_sessA`: vacuous. -/
theorem k3m1_sessA_probGuaranteesB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (_hr : M.rowsHold p_sessA h) (_hc : h.cpuFaults = false) (ℓ : Nat) :
    ProbGuaranteesB (M.execsB p_sessA h) (M.decl p_sessA) h.outsideTouches h.wall
      h.isolated h.freshRandom ℓ (M.initDom p_sessA) :=
  k3m1_sessFam_probGuaranteesB (sessFacts_p_sessA hE) ℓ

/-- The `ProbGuaranteesB` leg at `p_sessB`: vacuous. -/
theorem k3m1_sessB_probGuaranteesB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (_hr : M.rowsHold p_sessB h) (_hc : h.cpuFaults = false) (ℓ : Nat) :
    ProbGuaranteesB (M.execsB p_sessB h) (M.decl p_sessB) h.outsideTouches h.wall
      h.isolated h.freshRandom ℓ (M.initDom p_sessB) :=
  k3m1_sessFam_probGuaranteesB (sessFacts_p_sessB hE) ℓ

/-- Determinism over B for the session body is vacuous: it declares none. -/
theorem k3m1_sessFam_deterministicB {M : CodeModel} {txt : String} {base : Nat}
    (F : SessFacts M txt base) {h : Hw} :
    (M.decl txt).deterministic = true →
      DeterministicRuns (M.execsB txt h) (M.decl txt).outside := by
  intro hdet
  rw [F.deterministicF] at hdet
  cases hdet

/-- The determinism leg over B at `p_sessA`: vacuous. -/
theorem k3m1_sessA_deterministicB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (_hr : M.rowsHold p_sessA h)
    (hdet : (M.decl p_sessA).deterministic = true) (_hc : h.cpuFaults = false) :
    DeterministicRuns (M.execsB p_sessA h) (M.decl p_sessA).outside :=
  k3m1_sessFam_deterministicB (sessFacts_p_sessA hE) hdet

/-- The determinism leg over B at `p_sessB`: vacuous. -/
theorem k3m1_sessB_deterministicB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (_hr : M.rowsHold p_sessB h)
    (hdet : (M.decl p_sessB).deterministic = true) (_hc : h.cpuFaults = false) :
    DeterministicRuns (M.execsB p_sessB h) (M.decl p_sessB).outside :=
  k3m1_sessFam_deterministicB (sessFacts_p_sessB hE) hdet

/-- Shares over B for the session body are vacuous: it declares none. -/
theorem k3m1_sessFam_sharesB {M : CodeModel} {txt : String} {base : Nat} (F : SessFacts M txt base)
    {h : Hw} :
    SharesKeptB (M.execsB txt h) (M.code txt) h
      (fun c => (M.decl txt).outside c || deviceCtx txt c) (deviceCtx txt)
      (M.decl txt).share := by
  refine ⟨?_, ?_⟩
  · intro x _hx c d n _hout hshare
    rw [F.shareF d] at hshare
    cases hshare
  · intro b xs _ _ _ _ _ k c d n _hout hshare
    rw [F.shareF d] at hshare
    cases hshare

/-- The shares leg over B at `p_sessA`: vacuous. -/
theorem k3m1_sessA_sharesB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (_hr : M.rowsHold p_sessA h) (_hc : h.cpuFaults = false) :
    SharesKeptB (M.execsB p_sessA h) (M.code p_sessA) h
      (fun c => (M.decl p_sessA).outside c || deviceCtx p_sessA c) (deviceCtx p_sessA)
      (M.decl p_sessA).share :=
  k3m1_sessFam_sharesB (sessFacts_p_sessA hE)

/-- The shares leg over B at `p_sessB`: vacuous. -/
theorem k3m1_sessB_sharesB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (_hr : M.rowsHold p_sessB h) (_hc : h.cpuFaults = false) :
    SharesKeptB (M.execsB p_sessB h) (M.code p_sessB) h
      (fun c => (M.decl p_sessB).outside c || deviceCtx p_sessB c) (deviceCtx p_sessB)
      (M.decl p_sessB).share :=
  k3m1_sessFam_sharesB (sessFacts_p_sessB hE)

/-- Masked faults over B are vacuous for the session body: it declares none. -/
theorem k3m1_sessFam_faultsMaskedB {M : CodeModel} {txt : String} {base : Nat}
    (F : SessFacts M txt base) {h : Hw} (k : Nat) (pt : Option Nat) :
    (M.decl txt).faults = some (k, pt) →
      FaultsMasked (M.execsB txt h) (M.decl txt).outside k pt := by
  intro hf
  rw [F.faultsF] at hf
  cases hf

/-- The masked-faults leg over B at `p_sessA`: vacuous. -/
theorem k3m1_sessA_faultsMaskedB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (_hr : M.rowsHold p_sessA h) (k : Nat) (pt : Option Nat) :
    (M.decl p_sessA).faults = some (k, pt) →
      FaultsMasked (M.execsB p_sessA h) (M.decl p_sessA).outside k pt :=
  k3m1_sessFam_faultsMaskedB (sessFacts_p_sessA hE) k pt

/-- The masked-faults leg over B at `p_sessB`: vacuous. -/
theorem k3m1_sessB_faultsMaskedB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (_hr : M.rowsHold p_sessB h) (k : Nat) (pt : Option Nat) :
    (M.decl p_sessB).faults = some (k, pt) →
      FaultsMasked (M.execsB p_sessB h) (M.decl p_sessB).outside k pt :=
  k3m1_sessFam_faultsMaskedB (sessFacts_p_sessB hE) k pt

end Gabbro.Core.Goal.M1.Session
