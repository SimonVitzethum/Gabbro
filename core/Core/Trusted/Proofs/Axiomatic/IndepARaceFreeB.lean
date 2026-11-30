module

public import Core.Trusted.Proofs.Axiomatic.IndepARaceFree

/-
  Race freedom, continued: the remaining single-run guarantees of the shared-cell run and
  the independence statement. Imports the run and its happens-before infrastructure.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref
theorem runRaceFree_not_racefree : ¬ RaceFree runRaceFree := by
  intro h
  have hrace := h 3 4 ⟨0, 0, true, 0⟩ ⟨1, .read, 5, .na, 0, none⟩ none 0
    ⟨0, 0, true, 1⟩ ⟨0, .write, 5, .na, 0, none⟩ none 0 rfl rfl (by omega) rfl
    (Or.inr rfl) (Or.inl rfl)
  rcases hrace with hb | hb
  · exact runRaceFree_noHb34 hb
  · exact runRaceFree_noHb43 hb

theorem runRaceFree_current : Current runRaceFree := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hacc
    rcases runRaceFree_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
  · intro i c m ch r a hs
    rcases runRaceFree_event i _ hs with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c d h a hg
    rcases runRaceFree_event i _ hg with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq

theorem runRaceFree_noleak : NoLeak runRaceFree := by
  intro i c h hev hholds
  rcases runRaceFree_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRaceFree_confined : Confined runRaceFree := by
  intro i c d h a hgr
  rcases runRaceFree_event i _ hgr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · cases heq
  · cases heq
    refine ⟨?_, ?_⟩
    · have eAlloc : runRaceFree.event 0 =
          some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) := rfl
      have hg : Execution.Gives runRaceFree 0 ⟨0, 0, true, 0⟩ 0 :=
        gives_alloc_of eAlloc rfl
      refine ⟨0, runRaceFree_hb01, hg, ?_⟩
      intro l h1l h2l
      have l1 := runRaceFree_fwd _ _ h1l
      have l2 := runRaceFree_fwd _ _ h2l
      omega
    · have eAlloc : runRaceFree.event 0 =
          some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) := rfl
      have hc : Execution.Created runRaceFree 0 0 10 0 0 0 CellKind.data 0 :=
        created_of eAlloc
      refine ⟨0, 10, 0, 0, CellKind.data, 0, hc, runRaceFree_hb01, ?_⟩
      intro f hf
      exact False.elim (runRaceFree_noEnds f 0 0 hf)
  · cases heq
  · cases heq
  · cases heq

theorem runRaceFree_rightsshrink : RightsShrink runRaceFree := by
  intro i c h r hpr
  rcases runRaceFree_event i _ hpr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRaceFree_lockdiscipline : LockDiscipline runRaceFree := by
  refine ⟨?_, ?_⟩
  · intro i c l rank hacq
    rcases runRaceFree_event i _ hacq with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c l hrel
    rcases runRaceFree_event i _ hrel with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRaceFree_askprovenance : AskProvenance runRaceFree := by
  intro i c m hrecv
  rcases runRaceFree_event i _ hrecv with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRaceFree_devicephase : DevicePhase runRaceFree := by
  intro i c dev phase hdev
  rcases runRaceFree_event i _ hdev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRaceFree_activeonly : ActiveOnly runRaceFree := by
  intro i e hev hin
  obtain ⟨s, hpo, hshape, _⟩ := hin
  rcases hshape with h | ⟨k, h⟩
  · have hcl : (s = 0 ∧ (Ev.suspend e.ctx) = Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) ∨ (s = 1 ∧ (Ev.suspend e.ctx) = Ev.grant 0 1 ⟨0, 0, true, 0⟩ none) ∨ (s = 2 ∧ (Ev.suspend e.ctx) = Ev.spawn 0 1 0) ∨ (s = 3 ∧ (Ev.suspend e.ctx) = Ev.access ⟨0, 0, true, 0⟩ ⟨1, .read, 5, .na, 0, none⟩ none 0) ∨ (s = 4 ∧ (Ev.suspend e.ctx) = Ev.access ⟨0, 0, true, 1⟩ ⟨0, .write, 5, .na, 0, none⟩ none 0) := (runRaceFree_event s (Ev.suspend e.ctx) h)
    rcases hcl with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · exact Ev.noConfusion heq
    · exact Ev.noConfusion heq
    · exact Ev.noConfusion heq
    · exact Ev.noConfusion heq
    · exact Ev.noConfusion heq
  · have hcl : (s = 0 ∧ (Ev.stopCore e.ctx k) = Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) ∨ (s = 1 ∧ (Ev.stopCore e.ctx k) = Ev.grant 0 1 ⟨0, 0, true, 0⟩ none) ∨ (s = 2 ∧ (Ev.stopCore e.ctx k) = Ev.spawn 0 1 0) ∨ (s = 3 ∧ (Ev.stopCore e.ctx k) = Ev.access ⟨0, 0, true, 0⟩ ⟨1, .read, 5, .na, 0, none⟩ none 0) ∨ (s = 4 ∧ (Ev.stopCore e.ctx k) = Ev.access ⟨0, 0, true, 1⟩ ⟨0, .write, 5, .na, 0, none⟩ none 0) := (runRaceFree_event s (Ev.stopCore e.ctx k) h)
    rcases hcl with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · exact Ev.noConfusion heq
    · exact Ev.noConfusion heq
    · exact Ev.noConfusion heq
    · exact Ev.noConfusion heq
    · exact Ev.noConfusion heq
theorem runRaceFree_crashconsistent : CrashConsistent runRaceFree := by
  intro i hc
  rcases runRaceFree_event i _ hc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRaceFree_consttime : ConstTime runRaceFree 0 := by
  intro i c a b dur hct
  rcases runRaceFree_event i _ hct with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRaceFree_barriercomplete : BarrierComplete runRaceFree := by
  intro i c g hbar
  rcases runRaceFree_event i _ hbar with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRaceFree_jumpdeclared : JumpDeclared runRaceFree := by
  intro i c s hj
  rcases runRaceFree_event i _ hj with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRaceFree_nodownflow : NoDownFlow runRaceFree := by
  intro i c m ch r a hs
  rcases runRaceFree_event i _ hs with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRaceFree_cryptohygiene : CryptoHygiene runRaceFree := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hacc n size owner label purpose hcr
    rcases runRaceFree_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
      have ha0 := runRaceFree_allocAt n 0 size 0 owner label CellKind.key purpose hcr
      obtain ⟨c, dur, hev⟩ := hcr
      obtain ⟨rfl, hb0, hg0⟩ := ha0
      have eA0 : runRaceFree.event 0 =
          some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) := rfl
      rw [eA0] at hev
      cases hev
    · cases heq
      have ha0 := runRaceFree_allocAt n 0 size 0 owner label CellKind.key purpose hcr
      obtain ⟨c, dur, hev⟩ := hcr
      obtain ⟨rfl, hb0, hg0⟩ := ha0
      have eA0 : runRaceFree.event 0 =
          some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) := rfl
      rw [eA0] at hev
      cases hev
  · intro i c key nonce purpose algo d hcr
    rcases runRaceFree_event i _ hcr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key dest hwr
    rcases runRaceFree_event i _ hwr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRaceFree_erasure : Erasure runRaceFree := by
  intro i c d' hsw hdom n base size gen label kind purpose hcr hlab hhb
  rcases runRaceFree_event i _ hsw with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRaceFree_takebackorder : TakeBackOrder runRaceFree := by
  intro i c h htb n size owner label kind purpose hcr hlab
  rcases runRaceFree_event i _ htb with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRaceFree_budgetsmet : BudgetsMet runRaceFree (fun _ => none) := by
  intro d b hb
  change (none : Option Nat) = some b at hb
  cases hb

/-- Race freedom is independent: some run breaks it and satisfies all other guarantees. -/
theorem racefree_independent :
    ∃ (x : Execution) (d : Nat) (budget : Nat → Option Nat),
      (∀ j, j < guaranteeCount → j ≠ 4 → (GuaranteeList x d budget)[j]!) ∧
      ¬ (GuaranteeList x d budget)[4]! := by
  refine ⟨runRaceFree, 0, fun _ => none, ?_, ?_⟩
  · intro j hj hne
    have hj22 : j < 22 := hj
    have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨
        j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨
        j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show runRaceFree.WellFormed
      exact runRaceFree_wf
    · show Spatial runRaceFree
      exact runRaceFree_spatial
    · show Temporal runRaceFree
      exact runRaceFree_temporal
    · show Disjoint runRaceFree
      exact runRaceFree_disjoint
    · show Current runRaceFree
      exact runRaceFree_current
    · show NoLeak runRaceFree
      exact runRaceFree_noleak
    · show Confined runRaceFree
      exact runRaceFree_confined
    · show RightsShrink runRaceFree
      exact runRaceFree_rightsshrink
    · show LockDiscipline runRaceFree
      exact runRaceFree_lockdiscipline
    · show AskProvenance runRaceFree
      exact runRaceFree_askprovenance
    · show DevicePhase runRaceFree
      exact runRaceFree_devicephase
    · show ActiveOnly runRaceFree
      exact runRaceFree_activeonly
    · show CrashConsistent runRaceFree
      exact runRaceFree_crashconsistent
    · show ConstTime runRaceFree 0
      exact runRaceFree_consttime
    · show BarrierComplete runRaceFree
      exact runRaceFree_barriercomplete
    · show JumpDeclared runRaceFree
      exact runRaceFree_jumpdeclared
    · show NoDownFlow runRaceFree
      exact runRaceFree_nodownflow
    · show CryptoHygiene runRaceFree
      exact runRaceFree_cryptohygiene
    · show Erasure runRaceFree
      exact runRaceFree_erasure
    · show TakeBackOrder runRaceFree
      exact runRaceFree_takebackorder
    · show BudgetsMet runRaceFree (fun _ => none)
      exact runRaceFree_budgetsmet
  · show ¬ RaceFree runRaceFree
    exact runRaceFree_not_racefree

end Gabbro.Core.Axiomatic
