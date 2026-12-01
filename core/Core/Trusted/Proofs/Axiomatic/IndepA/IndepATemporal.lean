module

public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon

/-
  Temporal safety is independent: a run with a single erased handle breaks temporal safety
  (the handle is used but was never given and its cell never created) and satisfies every
  other single-run guarantee vacuously. The run has one event, so program order and
  synchronisation are empty and happens-before goes forward trivially.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The run that breaks temporal safety alone: one erased handle, nothing else. -/
def runTemporal : Execution :=
  Execution.ofList [Ev.erase 0 ⟨7, 3, true, 0⟩] (fun _ => 0) (fun _ => [])

/-- Every event of the run is the single erase. -/
theorem runTemporal_event : ∀ i v, runTemporal.event i = some v →
    i = 0 ∧ v = Ev.erase 0 ⟨7, 3, true, 0⟩ := by
  intro i v h
  have he : (([Ev.erase 0 ⟨7, 3, true, 0⟩] : List Ev)[i]? = some v) := h
  have hlen : i < 1 := (List.getElem_of_getElem? he).1
  by_cases h0 : i = 0
  · subst h0
    have e0 : runTemporal.event 0 = some (Ev.erase 0 ⟨7, 3, true, 0⟩) := rfl
    rw [e0] at h
    cases h
    exact (And.intro rfl rfl)
  · exfalso
    omega

/-- Synchronisation of the run goes forward (there is none). -/
theorem runTemporal_sw : ∀ i j, Sw runTemporal i j → i < j := by
  intro i j h
  rcases h with h | h | h | h | h
  · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw, hr1, ha1, hrf⟩ := h
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hi
    cases heq
  · obtain ⟨hlt, _⟩ := h
    exact hlt
  · obtain ⟨c, c', d, e, hi, hj, _⟩ := h
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hi
    cases heq
  · obtain ⟨c, c', hi, hj⟩ := h
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hi
    cases heq
  · obtain ⟨c, c', m, q, hi, hj, hq⟩ := h
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hi
    cases heq

theorem runTemporal_wf : runTemporal.WellFormed := by
  have w := ofList_wf [Ev.erase 0 ⟨7, 3, true, 0⟩] (fun _ => 0) (fun _ => []) runTemporal_sw
  exact w

theorem runTemporal_spatial : Spatial runTemporal := by
  intro i h e a d hacc
  obtain ⟨rfl, heq⟩ := runTemporal_event i _ hacc
  cases heq

theorem runTemporal_not_temporal : ¬ Temporal runTemporal := by
  intro h
  obtain ⟨ht, _, _⟩ := h
  have huse := ht 0 (Ev.erase 0 ⟨7, 3, true, 0⟩) 0 ⟨7, 3, true, 0⟩ rfl (And.intro rfl rfl)
  obtain ⟨hholds, _⟩ := huse
  obtain ⟨s, hbs, _, _⟩ := hholds
  have hlt := hb_forward_of (fun a b (hh : runTemporal.po a b) => hh.1) runTemporal_sw hbs
  omega

theorem runTemporal_disjoint : Disjoint runTemporal := by
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne _ _
  obtain ⟨c, dur, hev⟩ := ha
  obtain ⟨rfl, heq⟩ := runTemporal_event a _ hev
  cases heq

theorem runTemporal_racefree : RaceFree runTemporal := by
  intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj _ _ _ _
  obtain ⟨rfl, heq⟩ := runTemporal_event i _ hi
  cases heq

theorem runTemporal_current : Current runTemporal := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hacc
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hacc
    cases heq
  · intro i c m ch r a hs
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hs
    cases heq
  · intro i c d h a hg
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hg
    cases heq

theorem runTemporal_noleak : NoLeak runTemporal := by
  intro i c h hev hholds
  obtain ⟨rfl, heq⟩ := runTemporal_event i _ hev
  cases heq

theorem runTemporal_confined : Confined runTemporal := by
  intro i c d h a hgr
  obtain ⟨rfl, heq⟩ := runTemporal_event i _ hgr
  cases heq

theorem runTemporal_rightsshrink : RightsShrink runTemporal := by
  intro i c h r hpr
  obtain ⟨rfl, heq⟩ := runTemporal_event i _ hpr
  cases heq

theorem runTemporal_lockdiscipline : LockDiscipline runTemporal := by
  refine ⟨?_, ?_⟩
  · intro i c l rank hacq
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hacq
    cases heq
  · intro i c l hrel
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hrel
    cases heq

theorem runTemporal_askprovenance : AskProvenance runTemporal := by
  intro i c m hrecv
  obtain ⟨rfl, heq⟩ := runTemporal_event i _ hrecv
  cases heq

theorem runTemporal_devicephase : DevicePhase runTemporal := by
  intro i c dev phase hdev
  obtain ⟨rfl, heq⟩ := runTemporal_event i _ hdev
  cases heq

theorem runTemporal_activeonly : ActiveOnly runTemporal := by
  intro i e hev hin
  obtain ⟨s, hpo, hshape, _⟩ := hin
  rcases hshape with h | ⟨k, h⟩
  · have hcl : s = 0 ∧ (Ev.suspend e.ctx) = Ev.erase 0 ⟨7, 3, true, 0⟩ := (runTemporal_event s (Ev.suspend e.ctx) h); obtain ⟨rfl, heq⟩ := hcl; exact Ev.noConfusion heq
  · have hcl : s = 0 ∧ (Ev.stopCore e.ctx k) = Ev.erase 0 ⟨7, 3, true, 0⟩ := (runTemporal_event s (Ev.stopCore e.ctx k) h); obtain ⟨rfl, heq⟩ := hcl; exact Ev.noConfusion heq
theorem runTemporal_crashconsistent : CrashConsistent runTemporal := by
  intro i hc
  obtain ⟨rfl, heq⟩ := runTemporal_event i _ hc
  cases heq

theorem runTemporal_consttime : ConstTime runTemporal 0 := by
  intro i c a b dur hct
  obtain ⟨rfl, heq⟩ := runTemporal_event i _ hct
  cases heq

theorem runTemporal_barriercomplete : BarrierComplete runTemporal := by
  refine ⟨fun i c g _ hbar => ?_, fun i c g _ hbar => ?_⟩
  all_goals
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hbar
    cases heq

theorem runTemporal_jumpdeclared : JumpDeclared runTemporal := by
  intro i c s hj
  obtain ⟨rfl, heq⟩ := runTemporal_event i _ hj
  cases heq

theorem runTemporal_nodownflow : NoDownFlow runTemporal := by
  intro i c m ch r a hs
  obtain ⟨rfl, heq⟩ := runTemporal_event i _ hs
  cases heq

theorem runTemporal_cryptohygiene : CryptoHygiene runTemporal := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hacc n size owner label purpose hcr
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hacc
    cases heq
  · intro i c key nonce purpose algo d hcr
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hcr
    cases heq
  · intro i c key dest hwr
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hwr
    cases heq

theorem runTemporal_erasure : Erasure runTemporal := by
  intro i c d' hsw hdom n base size gen label kind purpose hcr hlab hhb
  obtain ⟨rfl, heq⟩ := runTemporal_event i _ hsw
  cases heq

theorem runTemporal_takebackorder : TakeBackOrder runTemporal := by
  intro i c h htb n size owner label kind purpose hcr hlab
  obtain ⟨rfl, heq⟩ := runTemporal_event i _ htb
  cases heq

theorem runTemporal_budgetsmet : BudgetsMet runTemporal (fun _ => none) := by
  intro d b hb
  change (none : Option Nat) = some b at hb
  cases hb

/-- Temporal safety is independent: some run breaks it and satisfies all other guarantees. -/
theorem temporal_independent :
    ∃ (x : Execution) (d : Nat) (budget : Nat → Option Nat),
      (∀ j, j < guaranteeCount → j ≠ 2 → (GuaranteeList x d budget)[j]!) ∧
      ¬ (GuaranteeList x d budget)[2]! := by
  refine ⟨runTemporal, 0, fun _ => none, ?_, ?_⟩
  · intro j hj hne
    have hj22 : j < 22 := hj
    have hdisj : j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨
        j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨
        j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show runTemporal.WellFormed
      exact runTemporal_wf
    · show Spatial runTemporal
      exact runTemporal_spatial
    · show Disjoint runTemporal
      exact runTemporal_disjoint
    · show RaceFree runTemporal
      exact runTemporal_racefree
    · show Current runTemporal
      exact runTemporal_current
    · show NoLeak runTemporal
      exact runTemporal_noleak
    · show Confined runTemporal
      exact runTemporal_confined
    · show RightsShrink runTemporal
      exact runTemporal_rightsshrink
    · show LockDiscipline runTemporal
      exact runTemporal_lockdiscipline
    · show AskProvenance runTemporal
      exact runTemporal_askprovenance
    · show DevicePhase runTemporal
      exact runTemporal_devicephase
    · show ActiveOnly runTemporal
      exact runTemporal_activeonly
    · show CrashConsistent runTemporal
      exact runTemporal_crashconsistent
    · show ConstTime runTemporal 0
      exact runTemporal_consttime
    · show BarrierComplete runTemporal
      exact runTemporal_barriercomplete
    · show JumpDeclared runTemporal
      exact runTemporal_jumpdeclared
    · show NoDownFlow runTemporal
      exact runTemporal_nodownflow
    · show CryptoHygiene runTemporal
      exact runTemporal_cryptohygiene
    · show Erasure runTemporal
      exact runTemporal_erasure
    · show TakeBackOrder runTemporal
      exact runTemporal_takebackorder
    · show BudgetsMet runTemporal (fun _ => none)
      exact runTemporal_budgetsmet
  · show ¬ Temporal runTemporal
    exact runTemporal_not_temporal

end Gabbro.Core.Axiomatic
