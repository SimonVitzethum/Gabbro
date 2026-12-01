module

public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon

/-
  Device phases are independent: changing a device phase without any device handle breaks
  device phases, while every other single-run guarantee holds vacuously. The run consists
  of a single event.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The run that breaks device phases alone: a phase change without a device handle. -/
def runDevicePhase : Execution :=
  Execution.ofList [Ev.devicePhase 0 7 1] (fun _ => 0) (fun _ => [])

/-- Every event of the run is the single phase change. -/
theorem runDevicePhase_event : ∀ i v, runDevicePhase.event i = some v →
    i = 0 ∧ v = Ev.devicePhase 0 7 1 := by
  intro i v h
  have he : (([Ev.devicePhase 0 7 1] : List Ev)[i]? = some v) := h
  have hlen : i < 1 := (List.getElem_of_getElem? he).1
  by_cases h0 : i = 0
  · subst h0
    have e0 : runDevicePhase.event 0 = some (Ev.devicePhase 0 7 1) := rfl
    rw [e0] at h
    cases h
    exact (And.intro rfl rfl)
  · exfalso
    omega

/-- Synchronisation of the run goes forward (there is none). -/
theorem runDevicePhase_sw : ∀ i j, Sw runDevicePhase i j → i < j := by
  intro i j h
  rcases h with h | h | h | h | h
  · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw, hr1, ha1, hrf⟩ := h
    obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hi
    cases heq
  · obtain ⟨hlt, _⟩ := h
    exact hlt
  · obtain ⟨c, c', d, e, hi, hj, _⟩ := h
    obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hi
    cases heq
  · obtain ⟨c, c', hi, hj⟩ := h
    obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hi
    cases heq
  · obtain ⟨c, c', m, q, hi, hj, _⟩ := h
    obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hi
    cases heq

theorem runDevicePhase_wf : runDevicePhase.WellFormed := by
  have w := ofList_wf [Ev.devicePhase 0 7 1] (fun _ => 0) (fun _ => []) runDevicePhase_sw
  exact w

/-- Happens-before of the run goes forward in the index. -/
theorem runDevicePhase_fwd : ∀ i j, Hb runDevicePhase i j → i < j := by
  intro i j h
  exact hb_forward_of (fun a b (hh : runDevicePhase.po a b) => hh.1) runDevicePhase_sw h

theorem runDevicePhase_spatial : Spatial runDevicePhase := by
  intro i h e a d hacc
  obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hacc
  cases heq

theorem runDevicePhase_temporal : Temporal runDevicePhase := by
  refine ⟨?_, ?_, ?_⟩
  · intro i ev c h hev huses
    obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hev
    cases heq
    cases huses
  · intro f g base gen hf hg
    rcases hf with ⟨c, h, d, hev, _, _⟩ | ⟨c, h, hev, _, _⟩ | ⟨c, h, hev, _, _⟩ | ⟨c, h, hev, _, _⟩
    · obtain ⟨rfl, heq⟩ := runDevicePhase_event f _ hev
      cases heq
    · obtain ⟨rfl, heq⟩ := runDevicePhase_event f _ hev
      cases heq
    · obtain ⟨rfl, heq⟩ := runDevicePhase_event f _ hev
      cases heq
    · obtain ⟨rfl, heq⟩ := runDevicePhase_event f _ hev
      cases heq
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb
    obtain ⟨c, dur, hev⟩ := ha
    obtain ⟨rfl, heq⟩ := runDevicePhase_event a _ hev
    cases heq

theorem runDevicePhase_disjoint : Disjoint runDevicePhase := by
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne _ _
  obtain ⟨c, dur, hev⟩ := ha
  obtain ⟨rfl, heq⟩ := runDevicePhase_event a _ hev
  cases heq

theorem runDevicePhase_racefree : RaceFree runDevicePhase := by
  intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj _ _ _ _
  obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hi
  cases heq

theorem runDevicePhase_current : Current runDevicePhase := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hacc
    obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hacc
    cases heq
  · intro i c m ch r a hs
    obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hs
    cases heq
  · intro i c d h a hg
    obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hg
    cases heq

theorem runDevicePhase_noleak : NoLeak runDevicePhase := by
  intro i c h hev hholds
  obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hev
  cases heq

theorem runDevicePhase_confined : Confined runDevicePhase := by
  intro i c d h a hgr
  obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hgr
  cases heq

theorem runDevicePhase_rightsshrink : RightsShrink runDevicePhase := by
  intro i c h r hpr
  obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hpr
  cases heq

theorem runDevicePhase_lockdiscipline : LockDiscipline runDevicePhase := by
  refine ⟨?_, ?_⟩
  · intro i c l rank hacq
    obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hacq
    cases heq
  · intro i c l hrel
    obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hrel
    cases heq

theorem runDevicePhase_askprovenance : AskProvenance runDevicePhase := by
  intro i c m hrecv
  obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hrecv
  cases heq

theorem runDevicePhase_not_devicephase : ¬ DevicePhase runDevicePhase := by
  intro h
  have hdev := h 0 0 7 1 rfl
  obtain ⟨h, hholds, _, _, _⟩ := hdev
  obtain ⟨s, hbs, _, _⟩ := hholds
  have hlt := runDevicePhase_fwd _ _ hbs
  omega

theorem runDevicePhase_activeonly : ActiveOnly runDevicePhase := by
  intro i e hev hin
  obtain ⟨s, hpo, hshape, _⟩ := hin
  rcases hshape with h | ⟨k, h⟩
  · have hcl : s = 0 ∧ (Ev.suspend e.ctx) = Ev.devicePhase 0 7 1 := (runDevicePhase_event s (Ev.suspend e.ctx) h); obtain ⟨rfl, heq⟩ := hcl; exact Ev.noConfusion heq
  · have hcl : s = 0 ∧ (Ev.stopCore e.ctx k) = Ev.devicePhase 0 7 1 := (runDevicePhase_event s (Ev.stopCore e.ctx k) h); obtain ⟨rfl, heq⟩ := hcl; exact Ev.noConfusion heq
theorem runDevicePhase_crashconsistent : CrashConsistent runDevicePhase := by
  intro i hc
  obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hc
  cases heq

theorem runDevicePhase_consttime : ConstTime runDevicePhase 0 := by
  intro i c a b dur hct
  obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hct
  cases heq

theorem runDevicePhase_barriercomplete : BarrierComplete runDevicePhase := by
  refine ⟨fun i c g _ hbar => ?_, fun i c g _ hbar => ?_⟩
  all_goals
    obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hbar
    cases heq

theorem runDevicePhase_jumpdeclared : JumpDeclared runDevicePhase := by
  intro i c s hj
  obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hj
  cases heq

theorem runDevicePhase_nodownflow : NoDownFlow runDevicePhase := by
  intro i c m ch r a hs
  obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hs
  cases heq

theorem runDevicePhase_cryptohygiene : CryptoHygiene runDevicePhase := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hacc n size owner label purpose hcr
    obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hacc
    cases heq
  · intro i c key nonce purpose algo d hcr
    obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hcr
    cases heq
  · intro i c key dest hwr
    obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hwr
    cases heq

theorem runDevicePhase_erasure : Erasure runDevicePhase := by
  intro i c d' hsw hdom n base size gen label kind purpose hcr hlab hhb
  obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ hsw
  cases heq

theorem runDevicePhase_takebackorder : TakeBackOrder runDevicePhase := by
  intro i c h htb n size owner label kind purpose hcr hlab
  obtain ⟨rfl, heq⟩ := runDevicePhase_event i _ htb
  cases heq

theorem runDevicePhase_budgetsmet : BudgetsMet runDevicePhase (fun _ => none) := by
  intro d b hb
  change (none : Option Nat) = some b at hb
  cases hb

/-- Device phases are independent: some run breaks them and satisfies all other guarantees. -/
theorem devicephase_independent :
    ∃ (x : Execution) (d : Nat) (budget : Nat → Option Nat),
      (∀ j, j < guaranteeCount → j ≠ 11 → (GuaranteeList x d budget)[j]!) ∧
      ¬ (GuaranteeList x d budget)[11]! := by
  refine ⟨runDevicePhase, 0, fun _ => none, ?_, ?_⟩
  · intro j hj hne
    have hj22 : j < 22 := hj
    have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
        j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨
        j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show runDevicePhase.WellFormed
      exact runDevicePhase_wf
    · show Spatial runDevicePhase
      exact runDevicePhase_spatial
    · show Temporal runDevicePhase
      exact runDevicePhase_temporal
    · show Disjoint runDevicePhase
      exact runDevicePhase_disjoint
    · show RaceFree runDevicePhase
      exact runDevicePhase_racefree
    · show Current runDevicePhase
      exact runDevicePhase_current
    · show NoLeak runDevicePhase
      exact runDevicePhase_noleak
    · show Confined runDevicePhase
      exact runDevicePhase_confined
    · show RightsShrink runDevicePhase
      exact runDevicePhase_rightsshrink
    · show LockDiscipline runDevicePhase
      exact runDevicePhase_lockdiscipline
    · show AskProvenance runDevicePhase
      exact runDevicePhase_askprovenance
    · show ActiveOnly runDevicePhase
      exact runDevicePhase_activeonly
    · show CrashConsistent runDevicePhase
      exact runDevicePhase_crashconsistent
    · show ConstTime runDevicePhase 0
      exact runDevicePhase_consttime
    · show BarrierComplete runDevicePhase
      exact runDevicePhase_barriercomplete
    · show JumpDeclared runDevicePhase
      exact runDevicePhase_jumpdeclared
    · show NoDownFlow runDevicePhase
      exact runDevicePhase_nodownflow
    · show CryptoHygiene runDevicePhase
      exact runDevicePhase_cryptohygiene
    · show Erasure runDevicePhase
      exact runDevicePhase_erasure
    · show TakeBackOrder runDevicePhase
      exact runDevicePhase_takebackorder
    · show BudgetsMet runDevicePhase (fun _ => none)
      exact runDevicePhase_budgetsmet
  · show ¬ DevicePhase runDevicePhase
    exact runDevicePhase_not_devicephase

end Gabbro.Core.Axiomatic
