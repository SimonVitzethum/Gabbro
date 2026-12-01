module

public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACurrent

/-
  Currency, continued: the remaining single-run guarantees of the stale-answer run and
  the independence statement. Imports the run and its happens-before infrastructure.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

theorem runCurrent_racefree : RaceFree runCurrent := by
  intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hne _ _ _
  rcases runCurrent_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · cases heq
    rcases runCurrent_event j _ hj with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ |
      ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩
    · cases heq2
    · cases heq2
    · cases heq2
    · cases heq2
    · cases heq2
      exact False.elim (hne rfl)

theorem runCurrent_noleak : NoLeak runCurrent := by
  intro i c h hev hholds
  rcases runCurrent_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_confined : Confined runCurrent := by
  intro i c d h a hgr
  rcases runCurrent_event i _ hgr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_rightsshrink : RightsShrink runCurrent := by
  intro i c h r hpr
  rcases runCurrent_event i _ hpr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_lockdiscipline : LockDiscipline runCurrent := by
  refine ⟨?_, ?_⟩
  · intro i c l rank hacq
    rcases runCurrent_event i _ hacq with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c l hrel
    rcases runCurrent_event i _ hrel with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_askprovenance : AskProvenance runCurrent := by
  intro i c m hrecv
  rcases runCurrent_event i _ hrecv with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · cases heq
  · cases heq
  · cases heq
    exact ⟨1, 0, rfl, runCurrent_hb12⟩
  · cases heq
    exact ⟨1, 0, rfl, runCurrent_hb13⟩
  · cases heq

theorem runCurrent_devicephase : DevicePhase runCurrent := by
  intro i c dev phase hdev
  rcases runCurrent_event i _ hdev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_activeonly : ActiveOnly runCurrent := by
  intro i e hev hin
  obtain ⟨s, hpo, hshape, _⟩ := hin
  rcases hshape with h | ⟨k, h⟩
  · have hcl : (s = 0 ∧ (Ev.suspend e.ctx) = Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) ∨ (s = 1 ∧ (Ev.suspend e.ctx) = Ev.ask 0 0) ∨ (s = 2 ∧ (Ev.suspend e.ctx) = Ev.recv 0 ⟨0, 0, 0⟩) ∨ (s = 3 ∧ (Ev.suspend e.ctx) = Ev.recv 0 ⟨0, 9, 0⟩) ∨ (s = 4 ∧ (Ev.suspend e.ctx) = Ev.access ⟨0, 0, true, 0⟩ ⟨0, .read, 5, .na, 0, none⟩ (some 2) 0) := (runCurrent_event s (Ev.suspend e.ctx) h)
    rcases hcl with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · simp at heq
    · simp at heq
    · simp at heq
    · simp at heq
    · simp at heq
  · have hcl : (s = 0 ∧ (Ev.stopCore e.ctx k) = Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) ∨ (s = 1 ∧ (Ev.stopCore e.ctx k) = Ev.ask 0 0) ∨ (s = 2 ∧ (Ev.stopCore e.ctx k) = Ev.recv 0 ⟨0, 0, 0⟩) ∨ (s = 3 ∧ (Ev.stopCore e.ctx k) = Ev.recv 0 ⟨0, 9, 0⟩) ∨ (s = 4 ∧ (Ev.stopCore e.ctx k) = Ev.access ⟨0, 0, true, 0⟩ ⟨0, .read, 5, .na, 0, none⟩ (some 2) 0) := (runCurrent_event s (Ev.stopCore e.ctx k) h)
    rcases hcl with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · simp at heq
    · simp at heq
    · simp at heq
    · simp at heq
    · simp at heq
theorem runCurrent_crashconsistent : CrashConsistent runCurrent := by
  intro i hc
  rcases runCurrent_event i _ hc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_consttime : ConstTime runCurrent 0 := by
  intro i c a b dur hct
  rcases runCurrent_event i _ hct with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_barriercomplete : BarrierComplete runCurrent := by
  refine ⟨fun i c g _ hbar => ?_, fun i c g _ hbar => ?_⟩
  all_goals
    rcases runCurrent_event i _ hbar with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_jumpdeclared : JumpDeclared runCurrent := by
  intro i c s hj
  rcases runCurrent_event i _ hj with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_nodownflow : NoDownFlow runCurrent := by
  intro i c m ch r a hs
  rcases runCurrent_event i _ hs with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_cryptohygiene : CryptoHygiene runCurrent := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hacc n size owner label purpose hcr
    rcases runCurrent_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
      have ha0 := runCurrent_allocAt n 0 size 0 owner label CellKind.key purpose hcr
      obtain ⟨c, dur, hev⟩ := hcr
      obtain ⟨rfl, hb0, hg0⟩ := ha0
      have eA0 : runCurrent.event 0 =
          some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) := rfl
      rw [eA0] at hev
      cases hev
  · intro i c key nonce purpose algo d hcr
    rcases runCurrent_event i _ hcr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key dest hwr
    rcases runCurrent_event i _ hwr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_erasure : Erasure runCurrent := by
  intro i c d' hsw hdom n base size gen label kind purpose hcr hlab hhb
  rcases runCurrent_event i _ hsw with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_takebackorder : TakeBackOrder runCurrent := by
  intro i c h htb n size owner label kind purpose hcr hlab
  rcases runCurrent_event i _ htb with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_budgetsmet : BudgetsMet runCurrent (fun _ => none) := by
  intro d b hb
  change (none : Option Nat) = some b at hb
  cases hb

/-- Currency is independent: some run breaks it and satisfies all other guarantees. -/
theorem current_independent :
    ∃ (x : Execution) (d : Nat) (budget : Nat → Option Nat),
      (∀ j, j < guaranteeCount → j ≠ 5 → (GuaranteeList x d budget)[j]!) ∧
      ¬ (GuaranteeList x d budget)[5]! := by
  refine ⟨runCurrent, 0, fun _ => none, ?_, ?_⟩
  · intro j hj hne
    have hj22 : j < 22 := hj
    have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨
        j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨
        j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show runCurrent.WellFormed
      exact runCurrent_wf
    · show Spatial runCurrent
      exact runCurrent_spatial
    · show Temporal runCurrent
      exact runCurrent_temporal
    · show Disjoint runCurrent
      exact runCurrent_disjoint
    · show RaceFree runCurrent
      exact runCurrent_racefree
    · show NoLeak runCurrent
      exact runCurrent_noleak
    · show Confined runCurrent
      exact runCurrent_confined
    · show RightsShrink runCurrent
      exact runCurrent_rightsshrink
    · show LockDiscipline runCurrent
      exact runCurrent_lockdiscipline
    · show AskProvenance runCurrent
      exact runCurrent_askprovenance
    · show DevicePhase runCurrent
      exact runCurrent_devicephase
    · show ActiveOnly runCurrent
      exact runCurrent_activeonly
    · show CrashConsistent runCurrent
      exact runCurrent_crashconsistent
    · show ConstTime runCurrent 0
      exact runCurrent_consttime
    · show BarrierComplete runCurrent
      exact runCurrent_barriercomplete
    · show JumpDeclared runCurrent
      exact runCurrent_jumpdeclared
    · show NoDownFlow runCurrent
      exact runCurrent_nodownflow
    · show CryptoHygiene runCurrent
      exact runCurrent_cryptohygiene
    · show Erasure runCurrent
      exact runCurrent_erasure
    · show TakeBackOrder runCurrent
      exact runCurrent_takebackorder
    · show BudgetsMet runCurrent (fun _ => none)
      exact runCurrent_budgetsmet
  · show ¬ Current runCurrent
    exact runCurrent_not_current

end Gabbro.Core.Axiomatic
