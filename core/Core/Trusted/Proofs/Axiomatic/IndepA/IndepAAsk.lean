module

public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon

/-
  Answer provenance is independent: receiving an answer nobody asked for breaks answer
  provenance, while every other single-run guarantee holds vacuously. The run consists of
  a single event.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref
/-- The run that breaks answer provenance alone: a receipt without a question. -/
def runAskProvenance : Execution :=
  Execution.ofList [Ev.recv 0 ⟨0, 0, 0⟩] (fun _ => 0) (fun _ => [])

/-- Every event of the run is the single receipt. -/
theorem runAskProvenance_event : ∀ i v, runAskProvenance.event i = some v →
    i = 0 ∧ v = Ev.recv 0 ⟨0, 0, 0⟩ := by
  intro i v h
  have he : (([Ev.recv 0 ⟨0, 0, 0⟩] : List Ev)[i]? = some v) := h
  have hlen : i < 1 := (List.getElem_of_getElem? he).1
  by_cases h0 : i = 0
  · subst h0
    have e0 : runAskProvenance.event 0 = some (Ev.recv 0 ⟨0, 0, 0⟩) := rfl
    rw [e0] at h
    cases h
    exact (And.intro rfl rfl)
  · exfalso
    omega

/-- Synchronisation of the run goes forward (there is none). -/
theorem runAskProvenance_sw : ∀ i j, Sw runAskProvenance i j → i < j := by
  intro i j h
  rcases h with h | h | h | h | h
  · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw, hr1, ha1, hrf⟩ := h
    obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hi
    cases heq
  · obtain ⟨hlt, _⟩ := h
    exact hlt
  · obtain ⟨c, c', d, e, hi, hj, _⟩ := h
    obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hi
    cases heq
  · obtain ⟨c, c', hi, hj⟩ := h
    obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hi
    cases heq
  · obtain ⟨c, c', m, q, hi, hj, _⟩ := h
    obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hi
    cases heq

theorem runAskProvenance_wf : runAskProvenance.WellFormed := by
  have w := ofList_wf [Ev.recv 0 ⟨0, 0, 0⟩] (fun _ => 0) (fun _ => []) runAskProvenance_sw
  exact w

theorem runAskProvenance_spatial : Spatial runAskProvenance := by
  intro i h e a d hacc
  obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hacc
  cases heq

theorem runAskProvenance_temporal : Temporal runAskProvenance := by
  refine ⟨?_, ?_, ?_⟩
  · intro i ev c h hev huses
    obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hev
    cases heq
    cases huses
  · intro f g base gen hf hg
    rcases hf with ⟨c, h, d, hev, _, _⟩ | ⟨c, h, hev, _, _⟩ | ⟨c, h, hev, _, _⟩ | ⟨c, h, hev, _, _⟩
    · obtain ⟨rfl, heq⟩ := runAskProvenance_event f _ hev
      cases heq
    · obtain ⟨rfl, heq⟩ := runAskProvenance_event f _ hev
      cases heq
    · obtain ⟨rfl, heq⟩ := runAskProvenance_event f _ hev
      cases heq
    · obtain ⟨rfl, heq⟩ := runAskProvenance_event f _ hev
      cases heq
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb
    obtain ⟨c, dur, hev⟩ := ha
    obtain ⟨rfl, heq⟩ := runAskProvenance_event a _ hev
    cases heq

theorem runAskProvenance_disjoint : Disjoint runAskProvenance := by
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne _ _
  obtain ⟨c, dur, hev⟩ := ha
  obtain ⟨rfl, heq⟩ := runAskProvenance_event a _ hev
  cases heq

theorem runAskProvenance_racefree : RaceFree runAskProvenance := by
  intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj _ _ _ _
  obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hi
  cases heq

theorem runAskProvenance_current : Current runAskProvenance := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hacc
    obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hacc
    cases heq
  · intro i c m ch r a hs
    obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hs
    cases heq
  · intro i c d h a hg
    obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hg
    cases heq

theorem runAskProvenance_noleak : NoLeak runAskProvenance := by
  intro i c h hev hholds
  obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hev
  cases heq

theorem runAskProvenance_confined : Confined runAskProvenance := by
  intro i c d h a hgr
  obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hgr
  cases heq

theorem runAskProvenance_rightsshrink : RightsShrink runAskProvenance := by
  intro i c h r hpr
  obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hpr
  cases heq

theorem runAskProvenance_lockdiscipline : LockDiscipline runAskProvenance := by
  refine ⟨?_, ?_⟩
  · intro i c l rank hacq
    obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hacq
    cases heq
  · intro i c l hrel
    obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hrel
    cases heq

theorem runAskProvenance_not_askprovenance : ¬ AskProvenance runAskProvenance := by
  intro h
  have hrecv : runAskProvenance.event 0 = some (Ev.recv 0 ⟨0, 0, 0⟩) := rfl
  have hex := h 0 0 ⟨0, 0, 0⟩ hrecv
  obtain ⟨a, c', ha, _⟩ := hex
  obtain ⟨rfl, heq⟩ := runAskProvenance_event a _ ha
  cases heq

theorem runAskProvenance_devicephase : DevicePhase runAskProvenance := by
  intro i c dev phase hdev
  obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hdev
  cases heq

theorem runAskProvenance_activeonly : ActiveOnly runAskProvenance := by
  intro i e hev hin
  obtain ⟨s, hpo, hshape, _⟩ := hin
  rcases hshape with h | ⟨k, h⟩
  · have hcl : s = 0 ∧ (Ev.suspend e.ctx) = Ev.recv 0 ⟨0, 0, 0⟩ := (runAskProvenance_event s (Ev.suspend e.ctx) h); obtain ⟨rfl, heq⟩ := hcl; exact Ev.noConfusion heq
  · have hcl : s = 0 ∧ (Ev.stopCore e.ctx k) = Ev.recv 0 ⟨0, 0, 0⟩ := (runAskProvenance_event s (Ev.stopCore e.ctx k) h); obtain ⟨rfl, heq⟩ := hcl; exact Ev.noConfusion heq
theorem runAskProvenance_crashconsistent : CrashConsistent runAskProvenance := by
  intro i hc
  obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hc
  cases heq

theorem runAskProvenance_consttime : ConstTime runAskProvenance 0 := by
  intro i c a b dur hct
  obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hct
  cases heq

theorem runAskProvenance_barriercomplete : BarrierComplete runAskProvenance := by
  refine ⟨fun i c g _ hbar => ?_, fun i c g _ hbar => ?_⟩
  all_goals
    obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hbar
    cases heq

theorem runAskProvenance_jumpdeclared : JumpDeclared runAskProvenance := by
  intro i c s hj
  obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hj
  cases heq

theorem runAskProvenance_nodownflow : NoDownFlow runAskProvenance := by
  intro i c m ch r a hs
  obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hs
  cases heq

theorem runAskProvenance_cryptohygiene : CryptoHygiene runAskProvenance := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hacc n size owner label purpose hcr
    obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hacc
    cases heq
  · intro i c key nonce purpose algo d hcr
    obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hcr
    cases heq
  · intro i c key dest hwr
    obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hwr
    cases heq

theorem runAskProvenance_erasure : Erasure runAskProvenance := by
  intro i c d' hsw hdom n base size gen label kind purpose hcr hlab hhb
  obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ hsw
  cases heq

theorem runAskProvenance_takebackorder : TakeBackOrder runAskProvenance := by
  intro i c h htb n size owner label kind purpose hcr hlab
  obtain ⟨rfl, heq⟩ := runAskProvenance_event i _ htb
  cases heq

theorem runAskProvenance_budgetsmet : BudgetsMet runAskProvenance (fun _ => none) := by
  intro d b hb
  change (none : Option Nat) = some b at hb
  cases hb

/-- Answer provenance is independent: some run breaks it and satisfies all other guarantees. -/
theorem askprovenance_independent :
    ∃ (x : Execution) (d : Nat) (budget : Nat → Option Nat),
      (∀ j, j < guaranteeCount → j ≠ 10 → (GuaranteeList x d budget)[j]!) ∧
      ¬ (GuaranteeList x d budget)[10]! := by
  refine ⟨runAskProvenance, 0, fun _ => none, ?_, ?_⟩
  · intro j hj hne
    have hj22 : j < 22 := hj
    have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
        j = 8 ∨ j = 9 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨
        j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show runAskProvenance.WellFormed
      exact runAskProvenance_wf
    · show Spatial runAskProvenance
      exact runAskProvenance_spatial
    · show Temporal runAskProvenance
      exact runAskProvenance_temporal
    · show Disjoint runAskProvenance
      exact runAskProvenance_disjoint
    · show RaceFree runAskProvenance
      exact runAskProvenance_racefree
    · show Current runAskProvenance
      exact runAskProvenance_current
    · show NoLeak runAskProvenance
      exact runAskProvenance_noleak
    · show Confined runAskProvenance
      exact runAskProvenance_confined
    · show RightsShrink runAskProvenance
      exact runAskProvenance_rightsshrink
    · show LockDiscipline runAskProvenance
      exact runAskProvenance_lockdiscipline
    · show DevicePhase runAskProvenance
      exact runAskProvenance_devicephase
    · show ActiveOnly runAskProvenance
      exact runAskProvenance_activeonly
    · show CrashConsistent runAskProvenance
      exact runAskProvenance_crashconsistent
    · show ConstTime runAskProvenance 0
      exact runAskProvenance_consttime
    · show BarrierComplete runAskProvenance
      exact runAskProvenance_barriercomplete
    · show JumpDeclared runAskProvenance
      exact runAskProvenance_jumpdeclared
    · show NoDownFlow runAskProvenance
      exact runAskProvenance_nodownflow
    · show CryptoHygiene runAskProvenance
      exact runAskProvenance_cryptohygiene
    · show Erasure runAskProvenance
      exact runAskProvenance_erasure
    · show TakeBackOrder runAskProvenance
      exact runAskProvenance_takebackorder
    · show BudgetsMet runAskProvenance (fun _ => none)
      exact runAskProvenance_budgetsmet
  · show ¬ AskProvenance runAskProvenance
    exact runAskProvenance_not_askprovenance

end Gabbro.Core.Axiomatic
