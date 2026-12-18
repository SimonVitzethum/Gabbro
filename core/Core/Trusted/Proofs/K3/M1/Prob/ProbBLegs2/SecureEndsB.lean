module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBEnds.ExecEndsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  The `Secure` leg over B at `p_ends` (assignment K3-W8, continuation r4; LegsGoal:
  34-35, B part): every execution is secret-free at every level, since its answers
  carry label `0`, which flows to every level, and it holds no access; the identity
  execution matches every execution and every extension.
-/

/-- Every execution of `p_ends` is secret-free at `ℓ`. -/
theorem pEnds_execsB_secretsZero {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hrows : M.rowsHold p_ends h) (ℓ : Nat) {x : Execution}
    (hx : M.execsB p_ends h x) : x.SecretsZero (M.decl p_ends).outside (M.decl p_ends).clearance ℓ := by
  have hform : ∀ i e, x.event i = some e → endsBEventForm e :=
    (pEnds_b_class hE hrows hx).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c m hev hnot
    rcases hform i _ hev with heq | ⟨d, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, hl, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m2, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
      refine (hnot ?_).elim
      rw [hl]
      exact Nat.zero_and ℓ
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
  · intro i hh e a d hev _ _ _
    rcases hform i _ hev with heq | ⟨d, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m2, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  · intro i c b sz g o l k pu du ly shp hev hout _
    rcases hform i _ hev with heq | ⟨d, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m2, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  · intro i c d hh a shp hev hout _ _
    rcases hform i _ hev with heq | ⟨d, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m2, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq
  · intro i c d hh shp hev hout _
    rcases hform i _ hev with heq | ⟨d, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨m2, heq, -, -⟩ | heq | heq | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩ <;> cases heq

/-- The `Secure` leg over B (LegsGoal:34-35, B part) at `p_ends`. -/
theorem k3m1_pEnds_secureB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hrows : M.rowsHold p_ends h) (_hf : h.faults = false) (_hc : h.cpuFaults = false)
    (ℓ : Nat) : M.Secure p_ends h ℓ (M.execsB p_ends h) := by
  intro x hx
  refine ⟨x, hx, pEnds_execsB_secretsZero hE hrows ℓ hx, (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))), rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro z hz hext
    exact ⟨z, hz, hext, pEnds_execsB_secretsZero hE hrows ℓ hz, (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))), rfl, rfl, rfl, rfl, rfl⟩
  · intro z' hz' hext
    exact ⟨z', hz', hext, (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))), rfl, rfl, rfl, rfl, rfl⟩

end Gabbro.Core.Goal.M1.ProbB
