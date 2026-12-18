module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemGuaranteesB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Secrecy and the vacuous probabilistic legs over machine B for `p_mem` (assignment
  K3-W2b): every execution of `p_mem` over B is allocation-failure-free. Every such execution
  carries only accesses by context `0`, which is not outside, and answers at label
  `0`, so it is secret-free at every level and the identity execution matches it;
  the family declares no probabilistic bound, determinism, share or fault
  envelope, so the remaining probabilistic legs over B are vacuous as over A.
-/

/-- Every execution of `p_mem` over B is secret-free at every level. -/
theorem execsB_secretsZero_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hrows : M.rowsHold txt h) (ℓ : Nat)
    {x : Execution}
    (hx : M.execsB txt h x) : x.SecretsZero (M.decl txt).outside (M.decl txt).clearance ℓ := by
  have hform : ∀ i e, x.event i = some e → BEventFormMem base e :=
    b_class_mem F hrows hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c m hev hnot
    rcases hform i _ hev with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
      ⟨m2, heq, hl, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
      ⟨l, heq⟩ | ⟨l', heq⟩
    · cases heq
    · cases heq
    · cases heq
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
  · intro i hh e a d hev hout _ _
    rcases hform i _ hev with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
      ⟨l, heq⟩ | ⟨l', heq⟩
    · cases heq
    · cases heq
    · cases heq
      rw [F.outsideF 0] at hout
      cases hout
    · cases heq
      rw [F.outsideF 0] at hout
      cases hout
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
  · intro i c b sz g o l k pu du ly shp hev hout _
    rcases hform i _ hev with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
      ⟨l, heq⟩ | ⟨l', heq⟩
    · cases heq
      rw [F.outsideF 0] at hout
      cases hout
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
  · intro i c d hh a shp hev hout _ _
    rcases hform i _ hev with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
      ⟨l, heq⟩ | ⟨l', heq⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
  · intro i c d hh shp hev hout _
    rcases hform i _ hev with ⟨b, gen, owner, dd, heq, -⟩ | ⟨dd, heq⟩ | ⟨b, g, dd, heq⟩ |
      ⟨b, g, rf, v, dd, heq⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | heq |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
      ⟨l, heq⟩ | ⟨l', heq⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq

    · cases heq
/-- Secrecy over machine B for `p_mem`, by the identity pairing. -/
theorem k3m1_memFam_secureB {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hrows : M.rowsHold txt h) (ℓ : Nat) :
    M.Secure txt h ℓ (M.execsB txt h) := by
  intro x hx
  refine ⟨x, hx, execsB_secretsZero_mem F hrows ℓ hx, (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))), rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro z hz hext
    exact ⟨z, hz, hext, execsB_secretsZero_mem F hrows ℓ hz, (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))), rfl, rfl, rfl, rfl, rfl⟩
  · intro z' hz' hext
    exact ⟨z', hz', hext, (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))), rfl, rfl, rfl, rfl, rfl⟩

/-- Secrecy over machine B at `p_mem`, for a model elaborating by `elaborateText`. -/
theorem k3m1_mem_secureB {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_mem h → ∀ ℓ, M.Secure p_mem h ℓ (M.execsB p_mem h) :=
  fun h hrows ℓ => k3m1_memFam_secureB (memFacts_p_mem hE) hrows ℓ

/-- The probabilistic guarantees over B for `p_mem` are vacuous. -/
theorem k3m1_memFam_probGuaranteesB {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (ℓ : Nat) :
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

/-- Determinism over B for `p_mem` is vacuous: it declares none. -/
theorem k3m1_memFam_deterministicB {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} :
    (M.decl txt).deterministic = true →
      DeterministicRuns (M.execsB txt h) (M.decl txt).outside := by
  intro hdet
  rw [F.deterministicF] at hdet
  cases hdet

/-- Shares over B for `p_mem` are vacuous: it declares none. -/
theorem k3m1_memFam_sharesB {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} :
    SharesKeptB (M.execsB txt h) (M.code txt) h
      (fun c => (M.decl txt).outside c || deviceCtx txt c) (deviceCtx txt)
      (M.decl txt).share := by
  refine ⟨?_, ?_⟩
  · intro x _ c d n _ hsh _ _ _ _ _ _ _
    have hnone := F.shareF d
    rw [hnone] at hsh
    cases hsh
  · intro b xs _ _ _ _ _ k c d n _ hsh _ _ _
    have hnone := F.shareF d
    rw [hnone] at hsh
    cases hsh

/-- Masked faults over B for `p_mem` are vacuous: it declares none. -/
theorem k3m1_memFam_faultsMaskedB {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (k : Nat) (pt : Option Nat) :
    (M.decl txt).faults = some (k, pt) →
      FaultsMasked (M.execsB txt h) (M.decl txt).outside k pt := by
  intro hf
  rw [F.faultsF] at hf
  cases hf

/-- The probabilistic guarantees over B at `p_mem`, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_mem_probGuaranteesB {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_mem h → h.cpuFaults = false → ∀ ℓ,
    ProbGuaranteesB (M.execsB p_mem h) (M.decl p_mem) h.outsideTouches h.wall
      h.isolated h.freshRandom ℓ (M.initDom p_mem) :=
  fun h _ _ ℓ => k3m1_memFam_probGuaranteesB (memFacts_p_mem hE) ℓ

end Gabbro.Core.Goal.M1.Inout
