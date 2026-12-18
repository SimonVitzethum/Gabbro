module

public import Core.Trusted.Proofs.K3.B.BridgeB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Secrecy over machine B for `p0` (assignment K3-B4): every execution of `p0` carries only answers
  at label `0` and no access, so it is secret-free at every level, and the identity execution
  matches every execution and every extension.
-/

/-- Every execution of `p0` is secret-free at every level: its answers carry label `0`, which
    flows to every level, and it holds no access. -/
theorem execsB_secretsZero_p0 {h : Hw} (hrows : M0.rowsHold p0 h) (ℓ : Nat) {x : Execution}
    (hx : M0.execsB p0 h x) : x.SecretsZero (M0.decl p0).outside (M0.decl p0).clearance ℓ := by
  have hform : ∀ i e, x.event i = some e → BEventForm e := b_class hrows hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c m hev hnot
    rcases hform i _ hev with heq | ⟨d, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, hl, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l2, heq⟩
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
  · intro i hh e a d hev _ _ _
    rcases hform i _ hev with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l2, heq⟩ <;> cases heq
  · intro i c b sz g o l k pu du ly shp hev hout _
    rcases hform i _ hev with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l2, heq⟩ <;> cases heq
  · intro i c d hh a shp hev hout _ _
    rcases hform i _ hev with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l2, heq⟩ <;> cases heq
  · intro i c d hh shp hev hout _
    rcases hform i _ hev with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l2, heq⟩ <;> cases heq

/-- Secrecy over machine B for `p0`, by the identity pairing: every execution is its own
    secret-free match, and every extension matches itself. -/
theorem k3_secureB {h : Hw} (hrows : M0.rowsHold p0 h) (ℓ : Nat) :
    M0.Secure p0 h ℓ (M0.execsB p0 h) := by
  intro x hx
  refine ⟨x, hx, execsB_secretsZero_p0 hrows ℓ hx, (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))), rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro z hz hext
    exact ⟨z, hz, hext, execsB_secretsZero_p0 hrows ℓ hz, (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))), rfl, rfl, rfl, rfl, rfl⟩
  · intro z' hz' hext
    exact ⟨z', hz', hext, (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))), rfl, rfl, rfl, rfl, rfl⟩

end Gabbro.Core.Goal
