module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn3.SjRunsB

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Secrecy over machine B at `p_spawnjoin`: every execution carries only answers whose
  labels flow to the observer level and no concentrated access, so it is secret-free,
  and the identity execution matches every execution and every extension. This is the
  family proof (`FamB/SecureB.lean`) over the classified form `SjBEventForm`.
-/

/-- Every execution of a `p_spawnjoin`-shaped program is secret-free at `ℓ` when every
    declared answer label flows to `ℓ`. -/
theorem sj_execsB_secretsZero {M : CodeModel} {p : String} {qlab : Nat → Nat}
    (hInstr : SjInstrTable (M.code p))
    (hentry0 : ∀ c, c ≠ 1 → (M.code p).entry c = 4) (hentry1 : (M.code p).entry 1 = 11)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    (ℓ : Nat) (hflows : ∀ q, Flows (qlab q) ℓ) {x : Execution}
    (hx : M.execsB p h x) : x.SecretsZero (M.decl p).outside (M.decl p).clearance ℓ := by
  have hform : ∀ i e, x.event i = some e → SjBEventForm qlab e :=
    sj_b_class hInstr hentry0 hentry1 hout hlabel hcpu hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c m hev hnot
    rcases hform i _ hev with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, hl, -⟩ | ⟨m2, heq, hl, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩
    · cases heq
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
      exact hflows m.qid
    · cases heq
      refine (hnot ?_).elim
      rw [hl]
      exact hflows m.qid
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
  · intro i hh e a d hev _ _ _
    rcases hform i _ hev with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · intro i c b sz g o l k pu du ly shp hev hout _
    rcases hform i _ hev with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · intro i c d hh a shp hev hout _ _
    rcases hform i _ hev with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · intro i c d hh shp hev hout _
    rcases hform i _ hev with heq | heq | heq | heq | ⟨dd, _rd, heq⟩ | ⟨dd, _rd, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨cell, w, heq⟩ | ⟨m2, heq, -, -⟩ | ⟨m2, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨pc, n, cell, w, sc, ds, heq, -⟩ |
      ⟨l0, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq

/-- Secrecy over machine B for a `p_spawnjoin`-shaped program (`sj_secureB`). -/
theorem sj_secureB {M : CodeModel} {p : String} {qlab : Nat → Nat}
    (hInstr : SjInstrTable (M.code p))
    (hentry0 : ∀ c, c ≠ 1 → (M.code p).entry c = 4) (hentry1 : (M.code p).entry 1 = 11)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {ℓ : Nat} (hflows : ∀ q, Flows (qlab q) ℓ) :
    M.Secure p h ℓ (M.execsB p h) := by
  intro x hx
  refine ⟨x, hx, sj_execsB_secretsZero hInstr hentry0 hentry1 hout hlabel hcpu ℓ hflows hx, (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))),
    rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro z hz hext
    exact ⟨z, hz, hext, sj_execsB_secretsZero hInstr hentry0 hentry1 hout hlabel hcpu ℓ hflows hz,
      (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))), rfl, rfl, rfl, rfl, rfl⟩
  · intro z' hz' hext
    exact ⟨z', hz', hext, (fun i a b ha hb _ => congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))), rfl, rfl, rfl, rfl, rfl⟩

/-- Secrecy over machine B at `p_spawnjoin` (`k3m1_spawnjoin_secureB`): every declared
    answer label is `0`, which flows to every level. -/
theorem k3m1_spawnjoin_secureB {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hcpu : h.cpuFaults = false) (ℓ : Nat) :
    M.Secure p_spawnjoin h ℓ (M.execsB p_spawnjoin h) := by
  have hout : ∀ c, (M.decl p_spawnjoin).outside c = false := by
    intro c
    have hdecl : M.decl p_spawnjoin = Decl.ofText p_spawnjoin := rfl
    rw [hdecl]
    exact pSpawnJoin_declAt.1 c
  exact sj_secureB (sjInstrTable_spawnjoin hE) (sjEntry_spawnjoin hE).1 (sjEntry_spawnjoin hE).2
    hout (fun q => sj_labelOfText q) hcpu (fun _ => Nat.zero_and ℓ)

end Gabbro.Core.Goal.M1
