module

public import Core.Trusted.Proofs.K3.M1.Conc.Session4.GenGuaranteesB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.Session2
open Gabbro.Core.Goal.M1.Session

/-!
  Secrecy over B for the generalised session body (the W5b pattern of
  `Conc/Session3/LegsB` generalised over `outFirst`): every receipt carries
  label `0` and no access occurs, so every execution is secret-free at every
  level and the identity execution matches (`Secure` over `execsB`).
-/

/-- Every execution of the generalised session body is secret-free. -/
theorem sessGen_execsB_secretsZero {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt)
    {h : Hw} (hc : h.cpuFaults = false) (ℓ : Nat) {x : Execution}
    (hx : M.execsB txt h x) : x.SecretsZero (M.decl txt).outside (M.decl txt).clearance ℓ := by
  have hform : ∀ i e, x.event i = some e → SessBEventForm e :=
    sessGen_b_class F hc hx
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

/-- Secrecy over B for the generalised session body, by identity pairing. -/
theorem k3m1_sessGenFam_secureB {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt)
    {h : Hw} (hc : h.cpuFaults = false) (ℓ : Nat) :
    M.Secure txt h ℓ (M.execsB txt h) := by
  intro x hx
  refine ⟨x, hx, sessGen_execsB_secretsZero F hc ℓ hx, (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))), rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro z hz hext
    exact ⟨z, hz, hext, sessGen_execsB_secretsZero F hc ℓ hz, (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))), rfl, rfl, rfl, rfl, rfl⟩
  · intro z' hz' hext
    exact ⟨z', hz', hext, (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))), rfl, rfl, rfl, rfl, rfl⟩

/-- The `Secure` over `execsB` leg at `p_sessC`, in the form of the leg table. -/
theorem k3m1_sessC_secureB {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_sessC h → h.faults = false → h.cpuFaults = false → ∀ ℓ,
      M.Secure p_sessC h ℓ (M.execsB p_sessC h) :=
  fun h hr _ hc ℓ =>
    k3m1_sessGenFam_secureB (sessGenFacts_p_sessC hE) hc ℓ

/-- Secrecy over B at `p_sessA`. -/
theorem k3m1_sessA_secureB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hr : M.rowsHold p_sessA h) (ℓ : Nat) :
    M.Secure p_sessA h ℓ (M.execsB p_sessA h) :=
  k3m1_sessGenFam_secureB (sessGenFacts_p_sessA hE)
    (pSessA_rowsHold_faultfree hE hr).2 ℓ

/-- Secrecy over B at `p_sessB`. -/
theorem k3m1_sessB_secureB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hr : M.rowsHold p_sessB h) (ℓ : Nat) :
    M.Secure p_sessB h ℓ (M.execsB p_sessB h) :=
  k3m1_sessGenFam_secureB (sessGenFacts_p_sessB hE)
    (pSessB_rowsHold_faultfree hE hr).2 ℓ

end Gabbro.Core.Goal.M1.Session4
