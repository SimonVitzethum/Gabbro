module

public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon

/-
  Lock discipline and answer provenance are independent. Releasing a lock nobody holds
  breaks lock discipline; receiving an answer nobody asked for breaks answer provenance.
  Both runs consist of a single event and satisfy every other single-run guarantee
  vacuously.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The run that breaks lock discipline alone: a release without an acquire. -/
def runLockDiscipline : Execution :=
  Execution.ofList [Ev.lockRelease 0 7] (fun _ => 0) (fun _ => [])

/-- Every event of the run is the single release. -/
theorem runLockDiscipline_event : ∀ i v, runLockDiscipline.event i = some v →
    i = 0 ∧ v = Ev.lockRelease 0 7 := by
  intro i v h
  have he : (([Ev.lockRelease 0 7] : List Ev)[i]? = some v) := h
  have hlen : i < 1 := (List.getElem_of_getElem? he).1
  by_cases h0 : i = 0
  · subst h0
    have e0 : runLockDiscipline.event 0 = some (Ev.lockRelease 0 7) := rfl
    rw [e0] at h
    cases h
    exact (And.intro rfl rfl)
  · exfalso
    omega

/-- Synchronisation of the run goes forward. -/
theorem runLockDiscipline_sw : ∀ i j, Sw runLockDiscipline i j → i < j := by
  intro i j h
  rcases h with h | h | h | h | h
  · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw, hr1, ha1, hrf⟩ := h
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hi
    cases heq
  · obtain ⟨hlt, _⟩ := h
    exact hlt
  · obtain ⟨c, c', d, e, hi, hj, _⟩ := h
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hi
    cases heq
  · obtain ⟨c, c', hi, hj⟩ := h
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hi
    cases heq
  · obtain ⟨c, c', m, q, hi, hj, _⟩ := h
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hi
    cases heq

theorem runLockDiscipline_wf : runLockDiscipline.WellFormed := by
  have w := ofList_wf [Ev.lockRelease 0 7] (fun _ => 0) (fun _ => []) runLockDiscipline_sw
  exact w

/-- Happens-before of the run goes forward in the index. -/
theorem runLockDiscipline_fwd : ∀ i j, Hb runLockDiscipline i j → i < j := by
  intro i j h
  exact hb_forward_of (fun a b (hh : runLockDiscipline.po a b) => hh.1) runLockDiscipline_sw h

theorem runLockDiscipline_spatial : Spatial runLockDiscipline := by
  intro i h e a d hacc
  obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hacc
  cases heq

theorem runLockDiscipline_temporal : Temporal runLockDiscipline := by
  refine ⟨?_, ?_, ?_⟩
  · intro i ev c h hev huses
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hev
    cases heq
    cases huses
  · intro f g base gen hf hg
    rcases hf with ⟨c, h, d, hev, _, _⟩ | ⟨c, h, hev, _, _⟩ | ⟨c, h, hev, _, _⟩ | ⟨c, h, hev, _, _⟩
    · obtain ⟨rfl, heq⟩ := runLockDiscipline_event f _ hev
      cases heq
    · obtain ⟨rfl, heq⟩ := runLockDiscipline_event f _ hev
      cases heq
    · obtain ⟨rfl, heq⟩ := runLockDiscipline_event f _ hev
      cases heq
    · obtain ⟨rfl, heq⟩ := runLockDiscipline_event f _ hev
      cases heq
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb
    obtain ⟨c, dur, hev⟩ := ha
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event a _ hev
    cases heq

theorem runLockDiscipline_disjoint : Disjoint runLockDiscipline := by
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne _ _
  obtain ⟨c, dur, hev⟩ := ha
  obtain ⟨rfl, heq⟩ := runLockDiscipline_event a _ hev
  cases heq

theorem runLockDiscipline_racefree : RaceFree runLockDiscipline := by
  intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj _ _ _ _
  obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hi
  cases heq

theorem runLockDiscipline_current : Current runLockDiscipline := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hacc
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hacc
    cases heq
  · intro i c m ch r a hs
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hs
    cases heq
  · intro i c d h a hg
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hg
    cases heq

theorem runLockDiscipline_noleak : NoLeak runLockDiscipline := by
  intro i c h hev hholds
  obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hev
  cases heq

theorem runLockDiscipline_confined : Confined runLockDiscipline := by
  intro i c d h a hgr
  obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hgr
  cases heq

theorem runLockDiscipline_rightsshrink : RightsShrink runLockDiscipline := by
  intro i c h r hpr
  obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hpr
  cases heq

theorem runLockDiscipline_not_lockdiscipline : ¬ LockDiscipline runLockDiscipline := by
  intro h
  obtain ⟨_, hrel⟩ := h
  have hholds := hrel 0 0 7 rfl
  obtain ⟨s, rank, hpo, _, _⟩ := hholds
  have hlt := runLockDiscipline_fwd _ _ (Hb.po hpo)
  omega

theorem runLockDiscipline_askprovenance : AskProvenance runLockDiscipline := by
  intro i c m hrecv
  obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hrecv
  cases heq

theorem runLockDiscipline_devicephase : DevicePhase runLockDiscipline := by
  intro i c dev phase hdev
  obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hdev
  cases heq

theorem runLockDiscipline_activeonly : ActiveOnly runLockDiscipline := by
  intro i e hev hin
  obtain ⟨s, hpo, hshape, _⟩ := hin
  rcases hshape with h | ⟨k, h⟩
  · have hcl : s = 0 ∧ (Ev.suspend e.ctx) = Ev.lockRelease 0 7 := (runLockDiscipline_event s (Ev.suspend e.ctx) h); obtain ⟨rfl, heq⟩ := hcl; exact Ev.noConfusion heq
  · have hcl : s = 0 ∧ (Ev.stopCore e.ctx k) = Ev.lockRelease 0 7 := (runLockDiscipline_event s (Ev.stopCore e.ctx k) h); obtain ⟨rfl, heq⟩ := hcl; exact Ev.noConfusion heq
theorem runLockDiscipline_crashconsistent : CrashConsistent runLockDiscipline := by
  intro i hc
  obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hc
  cases heq

theorem runLockDiscipline_consttime : ConstTime runLockDiscipline 0 := by
  intro i c a b dur hct
  obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hct
  cases heq

theorem runLockDiscipline_barriercomplete : BarrierComplete runLockDiscipline := by
  refine ⟨fun i c g _ hbar => ?_, fun i c g _ hbar => ?_⟩
  all_goals
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hbar
    cases heq

theorem runLockDiscipline_jumpdeclared : JumpDeclared runLockDiscipline := by
  intro i c s hj
  obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hj
  cases heq

theorem runLockDiscipline_nodownflow : NoDownFlow runLockDiscipline := by
  intro i c m ch r a hs
  obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hs
  cases heq

theorem runLockDiscipline_cryptohygiene : CryptoHygiene runLockDiscipline := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hacc n size owner label purpose hcr
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hacc
    cases heq
  · intro i c key nonce purpose algo d hcr
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hcr
    cases heq
  · intro i c key dest hwr
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hwr
    cases heq

theorem runLockDiscipline_erasure : Erasure runLockDiscipline := by
  intro i c d' hsw hdom n base size gen label kind purpose hcr hlab hhb
  obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hsw
  cases heq

theorem runLockDiscipline_takebackorder : TakeBackOrder runLockDiscipline := by
  intro i c h htb n size owner label kind purpose hcr hlab
  obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ htb
  cases heq

theorem runLockDiscipline_budgetsmet : BudgetsMet runLockDiscipline (fun _ => none) := by
  intro d b hb
  change (none : Option Nat) = some b at hb
  cases hb

/-- Lock discipline is independent: some run breaks it and satisfies all other guarantees. -/
theorem lockdiscipline_independent :
    ∃ (x : Execution) (d : Nat) (budget : Nat → Option Nat),
      (∀ j, j < guaranteeCount → j ≠ 9 → (GuaranteeList x d budget)[j]!) ∧
      ¬ (GuaranteeList x d budget)[9]! := by
  refine ⟨runLockDiscipline, 0, fun _ => none, ?_, ?_⟩
  · intro j hj hne
    have hj22 : j < 22 := hj
    have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
        j = 8 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨
        j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show runLockDiscipline.WellFormed
      exact runLockDiscipline_wf
    · show Spatial runLockDiscipline
      exact runLockDiscipline_spatial
    · show Temporal runLockDiscipline
      exact runLockDiscipline_temporal
    · show Disjoint runLockDiscipline
      exact runLockDiscipline_disjoint
    · show RaceFree runLockDiscipline
      exact runLockDiscipline_racefree
    · show Current runLockDiscipline
      exact runLockDiscipline_current
    · show NoLeak runLockDiscipline
      exact runLockDiscipline_noleak
    · show Confined runLockDiscipline
      exact runLockDiscipline_confined
    · show RightsShrink runLockDiscipline
      exact runLockDiscipline_rightsshrink
    · show AskProvenance runLockDiscipline
      exact runLockDiscipline_askprovenance
    · show DevicePhase runLockDiscipline
      exact runLockDiscipline_devicephase
    · show ActiveOnly runLockDiscipline
      exact runLockDiscipline_activeonly
    · show CrashConsistent runLockDiscipline
      exact runLockDiscipline_crashconsistent
    · show ConstTime runLockDiscipline 0
      exact runLockDiscipline_consttime
    · show BarrierComplete runLockDiscipline
      exact runLockDiscipline_barriercomplete
    · show JumpDeclared runLockDiscipline
      exact runLockDiscipline_jumpdeclared
    · show NoDownFlow runLockDiscipline
      exact runLockDiscipline_nodownflow
    · show CryptoHygiene runLockDiscipline
      exact runLockDiscipline_cryptohygiene
    · show Erasure runLockDiscipline
      exact runLockDiscipline_erasure
    · show TakeBackOrder runLockDiscipline
      exact runLockDiscipline_takebackorder
    · show BudgetsMet runLockDiscipline (fun _ => none)
      exact runLockDiscipline_budgetsmet
  · show ¬ LockDiscipline runLockDiscipline
    exact runLockDiscipline_not_lockdiscipline


end Gabbro.Core.Axiomatic
