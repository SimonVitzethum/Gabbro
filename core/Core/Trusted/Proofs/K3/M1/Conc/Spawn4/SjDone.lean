module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn4.SjClass

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  Done and not-done facts at `p_spawnjoin` for the units of the RefinesIdeal
  proof (assignment K3-W6b), from the classification in `SjClass`.
-/

/-- Context `1` is done at every `SjInv` state: its only step is the visible stop. -/
theorem sj_done1 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hf : h.faults = false) (hc : h.cpuFaults = false) {u : CSys} (hu : SjInv u) :
    Done (impl M p_spawnjoin h) 1 u := by
  intro l v hstep hactor
  obtain ⟨-, -, hpcfact⟩ := implStep_sj_class hE hf hc hu hstep
  rcases hpcfact with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨c, m, rfl, -⟩ | ⟨rfl, -⟩ | ⟨x, rfl, -⟩ | ⟨c, pc, n, sc, ds, rfl, -⟩ | ⟨cell, w, rfl, -⟩
  · have h01 := Option.some.inj (FamB.impl_actor_jump.symm.trans hactor)
    exact absurd h01 (by omega)
  · have h01 := Option.some.inj (sj_actor_send.symm.trans hactor)
    exact absurd h01 (by omega)
  · have h01 := Option.some.inj (sj_actor_spawn.symm.trans hactor)
    exact absurd h01 (by omega)
  · have h01 := Option.some.inj (sj_actor_join.symm.trans hactor)
    exact absurd h01 (by omega)
  · exact sj_visible_end
  · have hcontra := sj_actor_recv.symm.trans hactor
    cases hcontra
  · have hcontra := sj_actor_crash.symm.trans hactor
    cases hcontra
  · have hcontra := sj_actor_writeBack.symm.trans hactor
    cases hcontra
  · have hcontra := sj_actor_spec.symm.trans hactor
    cases hcontra
  · have hcontra := FamB.impl_actor_noise.symm.trans hactor
    cases hcontra

/-- Context `0` is done at the addresses of `p_spawnjoin` whose instruction is
    visible: `5, 6, 7, 8, 9, 12`. -/
theorem sj_done0 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hf : h.faults = false) (hc : h.cpuFaults = false) {u : CSys} (hu : SjInv u)
    (hpc : (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7 ∨
      (u.ctl 0).pc = 8 ∨ (u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 12) :
    Done (impl M p_spawnjoin h) 0 u := by
  intro l v hstep hactor
  obtain ⟨-, -, hpcfact⟩ := implStep_sj_class hE hf hc hu hstep
  rcases hpcfact with ⟨rfl, h1⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨c, m, rfl, -⟩ | ⟨rfl, -⟩ | ⟨x, rfl, -⟩ | ⟨c, pc, n, sc, ds, rfl, -⟩ | ⟨cell, w, rfl, -⟩
  · exfalso
    rcases h1 with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨h2, -⟩ <;>
      rcases hpc with h3 | h3 | h3 | h3 | h3 | h3 <;> omega
  · exact sj_visible_send
  · exact sj_visible_spawn
  · exact sj_visible_join
  · have h01 := Option.some.inj (sj_actor_end.symm.trans hactor)
    exact absurd h01 (by omega)
  · have hcontra := sj_actor_recv.symm.trans hactor
    cases hcontra
  · have hcontra := sj_actor_crash.symm.trans hactor
    cases hcontra
  · have hcontra := sj_actor_writeBack.symm.trans hactor
    cases hcontra
  · have hcontra := sj_actor_spec.symm.trans hactor
    cases hcontra
  · have hcontra := FamB.impl_actor_noise.symm.trans hactor
    cases hcontra

/-- Context `0` is not done at the jumps `7` and `10` of `p_spawnjoin`: the
    invisible jump step stands there. -/
theorem sj_not_done0 {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hf : h.faults = false) (hc : h.cpuFaults = false) {u : CSys} (hu : SjInv u)
    (hpc : (u.ctl 0).pc = 10 ∨ (u.ctl 0).pc = 13) :
    ¬ Done (impl M p_spawnjoin h) 0 u := by
  intro hdone
  have hf' : ({ h with isolated := fun _ => false, wall := fun _ => 0 } : Hw).faults =
      false := hf
  have hc' : ({ h with isolated := fun _ => false, wall := fun _ => 0 } : Hw).cpuFaults =
      false := hc
  obtain ⟨d, cell, wt, v, hcstep, -, -⟩ := jump_step_sj hf' hc' hu hpc
  have hro : readsOthers (M.code p_spawnjoin) u (.act 0 none false d cell wt false) =
      false := by
    have hinstr1 : (M.code p_spawnjoin).instr (u.ctl 0).pc =
        some (.jump 12) := by
      rw [pSpawnJoin_code_of hE, pSpawnJoin_instr]
      rcases hpc with h1 | h1 <;>
        simp only [h1, show ¬ ((10 : Nat) = 4) by omega, show ¬ ((10 : Nat) = 5) by omega,
          show ¬ ((10 : Nat) = 6) by omega, show ¬ ((10 : Nat) = 7) by omega,
          show ¬ ((10 : Nat) = 8) by omega, show ¬ ((10 : Nat) = 9) by omega,
          show ¬ ((13 : Nat) = 4) by omega, show ¬ ((13 : Nat) = 5) by omega,
          show ¬ ((13 : Nat) = 6) by omega, show ¬ ((13 : Nat) = 7) by omega,
          show ¬ ((13 : Nat) = 8) by omega, show ¬ ((13 : Nat) = 9) by omega,
          show ¬ ((13 : Nat) = 10) by omega, show ¬ ((13 : Nat) = 11) by omega,
          show ¬ ((13 : Nat) = 12) by omega, ↓reduceIte]
    simp only [readsOthers, hinstr1]
  have hstepimpl : (impl M p_spawnjoin h).step u (some FamB.f1JumpLabel) v := by
    refine ⟨some (.act 0 none false d cell wt false), fun _ => 0, ?_, ?_⟩
    · rw [pSpawnJoin_code_of hE]
      exact hcstep
    · simp only [Option.map_some, CEv.untimed, Option.map_none, FamB.f1JumpLabel, hro,
        Option.some.injEq, Prod.mk.injEq]
      rfl
  have hvis := hdone _ v hstepimpl FamB.impl_actor_jump
  rw [FamB.impl_visible_jump] at hvis
  exact Bool.false_ne_true hvis


end Gabbro.Core.Goal.M1
