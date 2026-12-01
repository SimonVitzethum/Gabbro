module

public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon

/-
  Confinement is independent: a lone grant breaks confinement (the granter holds nothing)
  and satisfies every other single-run guarantee vacuously. The run consists of a single
  event.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref
/-- The run that breaks confinement alone: a grant of a handle nobody holds. -/
def runConfined : Execution :=
  Execution.ofList [Ev.grant 0 1 ⟨0, 0, true, 0⟩ none] (fun _ => 0) (fun _ => [])

/-- Every event of the run is the single grant. -/
theorem runConfined_event : ∀ i v, runConfined.event i = some v →
    i = 0 ∧ v = Ev.grant 0 1 ⟨0, 0, true, 0⟩ none := by
  intro i v h
  have he : (([Ev.grant 0 1 ⟨0, 0, true, 0⟩ none] : List Ev)[i]? = some v) := h
  have hlen : i < 1 := (List.getElem_of_getElem? he).1
  by_cases h0 : i = 0
  · subst h0
    have e0 : runConfined.event 0 =
        some (Ev.grant 0 1 ⟨0, 0, true, 0⟩ none) := rfl
    rw [e0] at h
    cases h
    exact (And.intro rfl rfl)
  · exfalso
    omega

/-- Synchronisation of the run goes forward (there is none). -/
theorem runConfined_sw : ∀ i j, Sw runConfined i j → i < j := by
  intro i j h
  rcases h with h | h | h | h | h
  · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw, hr1, ha1, hrf⟩ := h
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hi
    cases heq
  · obtain ⟨hlt, _⟩ := h
    exact hlt
  · obtain ⟨c, c', d, e, hi, hj, _⟩ := h
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hi
    cases heq
  · obtain ⟨c, c', hi, hj⟩ := h
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hi
    cases heq
  · obtain ⟨c, c', m, q, hi, hj, _⟩ := h
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hi
    cases heq

theorem runConfined_wf : runConfined.WellFormed := by
  have w := ofList_wf [Ev.grant 0 1 ⟨0, 0, true, 0⟩ none] (fun _ => 0) (fun _ => [])
    runConfined_sw
  exact w

/-- Happens-before of the run goes forward in the index. -/
theorem runConfined_fwd : ∀ i j, Hb runConfined i j → i < j := by
  intro i j h
  exact hb_forward_of (fun a b (hh : runConfined.po a b) => hh.1) runConfined_sw h

theorem runConfined_spatial : Spatial runConfined := by
  intro i h e a d hacc
  obtain ⟨rfl, heq⟩ := runConfined_event i _ hacc
  cases heq

theorem runConfined_temporal : Temporal runConfined := by
  refine ⟨?_, ?_, ?_⟩
  · intro i ev c h hev huses
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hev
    cases heq
    cases huses
  · intro f g base gen hf hg
    rcases hf with ⟨c, h, d, hev, _, _⟩ | ⟨c, h, hev, _, _⟩ | ⟨c, h, hev, _, _⟩ | ⟨c, h, hev, _, _⟩
    · obtain ⟨rfl, heq⟩ := runConfined_event f _ hev
      cases heq
    · obtain ⟨rfl, heq⟩ := runConfined_event f _ hev
      cases heq
    · obtain ⟨rfl, heq⟩ := runConfined_event f _ hev
      cases heq
    · obtain ⟨rfl, heq⟩ := runConfined_event f _ hev
      cases heq
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb
    obtain ⟨c, dur, hev⟩ := ha
    obtain ⟨rfl, heq⟩ := runConfined_event a _ hev
    cases heq

theorem runConfined_disjoint : Disjoint runConfined := by
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne _ _
  obtain ⟨c, dur, hev⟩ := ha
  obtain ⟨rfl, heq⟩ := runConfined_event a _ hev
  cases heq

theorem runConfined_racefree : RaceFree runConfined := by
  intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj _ _ _ _
  obtain ⟨rfl, heq⟩ := runConfined_event i _ hi
  cases heq

theorem runConfined_current : Current runConfined := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hacc
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hacc
    cases heq
  · intro i c m ch r a hs
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hs
    cases heq
  · intro i c d h a hg
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hg
    cases heq

theorem runConfined_noleak : NoLeak runConfined := by
  intro i c h hev hholds
  obtain ⟨rfl, heq⟩ := runConfined_event i _ hev
  cases heq

theorem runConfined_not_confined : ¬ Confined runConfined := by
  intro h
  have hconf := h 0 0 1 ⟨0, 0, true, 0⟩ none rfl
  obtain ⟨hholds, _⟩ := hconf
  obtain ⟨s, hbs, _, _⟩ := hholds
  have hlt := runConfined_fwd _ _ hbs
  omega

theorem runConfined_rightsshrink : RightsShrink runConfined := by
  intro i c h r hpr
  obtain ⟨rfl, heq⟩ := runConfined_event i _ hpr
  cases heq

theorem runConfined_lockdiscipline : LockDiscipline runConfined := by
  refine ⟨?_, ?_⟩
  · intro i c l rank hacq
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hacq
    cases heq
  · intro i c l hrel
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hrel
    cases heq

theorem runConfined_askprovenance : AskProvenance runConfined := by
  intro i c m hrecv
  obtain ⟨rfl, heq⟩ := runConfined_event i _ hrecv
  cases heq

theorem runConfined_devicephase : DevicePhase runConfined := by
  intro i c dev phase hdev
  obtain ⟨rfl, heq⟩ := runConfined_event i _ hdev
  cases heq

theorem runConfined_activeonly : ActiveOnly runConfined := by
  intro i e hev hin
  obtain ⟨s, hpo, hshape, _⟩ := hin
  rcases hshape with h | ⟨k, h⟩
  · have hcl : s = 0 ∧ (Ev.suspend e.ctx) = Ev.grant 0 1 ⟨0, 0, true, 0⟩ none := (runConfined_event s (Ev.suspend e.ctx) h); obtain ⟨rfl, heq⟩ := hcl; exact Ev.noConfusion heq
  · have hcl : s = 0 ∧ (Ev.stopCore e.ctx k) = Ev.grant 0 1 ⟨0, 0, true, 0⟩ none := (runConfined_event s (Ev.stopCore e.ctx k) h); obtain ⟨rfl, heq⟩ := hcl; exact Ev.noConfusion heq
theorem runConfined_crashconsistent : CrashConsistent runConfined := by
  intro i hc
  obtain ⟨rfl, heq⟩ := runConfined_event i _ hc
  cases heq

theorem runConfined_consttime : ConstTime runConfined 0 := by
  intro i c a b dur hct
  obtain ⟨rfl, heq⟩ := runConfined_event i _ hct
  cases heq

theorem runConfined_barriercomplete : BarrierComplete runConfined := by
  refine ⟨fun i c g _ hbar => ?_, fun i c g _ hbar => ?_⟩
  all_goals
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hbar
    cases heq

theorem runConfined_jumpdeclared : JumpDeclared runConfined := by
  intro i c s hj
  obtain ⟨rfl, heq⟩ := runConfined_event i _ hj
  cases heq

theorem runConfined_nodownflow : NoDownFlow runConfined := by
  intro i c m ch r a hs
  obtain ⟨rfl, heq⟩ := runConfined_event i _ hs
  cases heq

theorem runConfined_cryptohygiene : CryptoHygiene runConfined := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hacc n size owner label purpose hcr
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hacc
    cases heq
  · intro i c key nonce purpose algo d hcr
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hcr
    cases heq
  · intro i c key dest hwr
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hwr
    cases heq

theorem runConfined_erasure : Erasure runConfined := by
  intro i c d' hsw hdom n base size gen label kind purpose hcr hlab hhb
  obtain ⟨rfl, heq⟩ := runConfined_event i _ hsw
  cases heq

theorem runConfined_takebackorder : TakeBackOrder runConfined := by
  intro i c h htb n size owner label kind purpose hcr hlab
  obtain ⟨rfl, heq⟩ := runConfined_event i _ htb
  cases heq

theorem runConfined_budgetsmet : BudgetsMet runConfined (fun _ => none) := by
  intro d b hb
  change (none : Option Nat) = some b at hb
  cases hb

/-- Confinement is independent: some run breaks it and satisfies all other guarantees. -/
theorem confined_independent :
    ∃ (x : Execution) (d : Nat) (budget : Nat → Option Nat),
      (∀ j, j < guaranteeCount → j ≠ 7 → (GuaranteeList x d budget)[j]!) ∧
      ¬ (GuaranteeList x d budget)[7]! := by
  refine ⟨runConfined, 0, fun _ => none, ?_, ?_⟩
  · intro j hj hne
    have hj22 : j < 22 := hj
    have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 8 ∨
        j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨
        j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show runConfined.WellFormed
      exact runConfined_wf
    · show Spatial runConfined
      exact runConfined_spatial
    · show Temporal runConfined
      exact runConfined_temporal
    · show Disjoint runConfined
      exact runConfined_disjoint
    · show RaceFree runConfined
      exact runConfined_racefree
    · show Current runConfined
      exact runConfined_current
    · show NoLeak runConfined
      exact runConfined_noleak
    · show RightsShrink runConfined
      exact runConfined_rightsshrink
    · show LockDiscipline runConfined
      exact runConfined_lockdiscipline
    · show AskProvenance runConfined
      exact runConfined_askprovenance
    · show DevicePhase runConfined
      exact runConfined_devicephase
    · show ActiveOnly runConfined
      exact runConfined_activeonly
    · show CrashConsistent runConfined
      exact runConfined_crashconsistent
    · show ConstTime runConfined 0
      exact runConfined_consttime
    · show BarrierComplete runConfined
      exact runConfined_barriercomplete
    · show JumpDeclared runConfined
      exact runConfined_jumpdeclared
    · show NoDownFlow runConfined
      exact runConfined_nodownflow
    · show CryptoHygiene runConfined
      exact runConfined_cryptohygiene
    · show Erasure runConfined
      exact runConfined_erasure
    · show TakeBackOrder runConfined
      exact runConfined_takebackorder
    · show BudgetsMet runConfined (fun _ => none)
      exact runConfined_budgetsmet
  · show ¬ Confined runConfined
    exact runConfined_not_confined

end Gabbro.Core.Axiomatic
