module

public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon

/-
  Disjointness is independent: two overlapping allocations with nothing else break disjointness
  (neither cell ends before the other is created) while temporal safety and every other
  single-run guarantee hold vacuously. The two allocations share no context edge beyond
  program order, and no synchronisation exists.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The run that breaks disjointness alone: two overlapping live allocations. -/
def runDisjoint : Execution :=
  Execution.ofList
    [Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0,
     Ev.alloc 0 5 10 0 0 0 CellKind.data 0 0]
    (fun _ => 0) (fun _ => [])

/-- Every event of the run is one of the two allocations. -/
theorem runDisjoint_event : ∀ i v, runDisjoint.event i = some v →
    (i = 0 ∧ v = Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) ∨
    (i = 1 ∧ v = Ev.alloc 0 5 10 0 0 0 CellKind.data 0 0) := by
  intro i v h
  have he : (([Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0,
    Ev.alloc 0 5 10 0 0 0 CellKind.data 0 0] : List Ev)[i]? = some v) := h
  have hlen : i < 2 := (List.getElem_of_getElem? he).1
  by_cases h0 : i = 0
  · subst h0
    have e0 : runDisjoint.event 0 =
        some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) := rfl
    rw [e0] at h
    cases h
    exact Or.inl (And.intro rfl rfl)
  · by_cases h1 : i = 1
    · subst h1
      have e1 : runDisjoint.event 1 =
          some (Ev.alloc 0 5 10 0 0 0 CellKind.data 0 0) := rfl
      rw [e1] at h
      cases h
      exact Or.inr (And.intro rfl rfl)
    · exfalso
      omega

/-- No cell ever ends in the run. -/
theorem runDisjoint_noEnds : ∀ f base gen, ¬ runDisjoint.Ends f base gen := by
  intro f base gen hends
  rcases hends with ⟨c, h, d, hev, _, _⟩ | ⟨c, h, hev, _, _⟩ | ⟨c, h, hev, _, _⟩ | ⟨c, h, hev, _, _⟩
  · rcases runDisjoint_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases runDisjoint_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases runDisjoint_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases runDisjoint_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

/-- Every created cell of the run is one of the two allocations. -/
theorem runDisjoint_allocAt : ∀ a base size gen owner label kind purpose,
    runDisjoint.Created a base size gen owner label kind purpose →
    (a = 0 ∧ base = 0 ∧ gen = 0) ∨ (a = 1 ∧ base = 5 ∧ gen = 0) := by
  intro a base size gen owner label kind purpose hcr
  obtain ⟨c, dur, hev⟩ := hcr
  rcases runDisjoint_event a _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · cases heq
    exact Or.inl (And.intro rfl (And.intro rfl rfl))
  · cases heq
    exact Or.inr (And.intro rfl (And.intro rfl rfl))

/-- Synchronisation of the run goes forward (there is none). -/
theorem runDisjoint_sw : ∀ i j, Sw runDisjoint i j → i < j := by
  intro i j h
  rcases h with h | h | h | h | h
  · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw, hr1, ha1, hrf⟩ := h
    rcases runDisjoint_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · obtain ⟨hlt, _⟩ := h
    exact hlt
  · obtain ⟨c, c', d, e, hi, hj, _⟩ := h
    rcases runDisjoint_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · obtain ⟨c, c', hi, hj⟩ := h
    rcases runDisjoint_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · obtain ⟨c, c', m, q, hi, hj, hq⟩ := h
    rcases runDisjoint_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_wf : runDisjoint.WellFormed := by
  have w := ofList_wf
    [Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0,
     Ev.alloc 0 5 10 0 0 0 CellKind.data 0 0]
    (fun _ => 0) (fun _ => []) runDisjoint_sw
  exact w

theorem runDisjoint_spatial : Spatial runDisjoint := by
  intro i h e a d hacc
  rcases runDisjoint_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_temporal : Temporal runDisjoint := by
  refine ⟨?_, ?_, ?_⟩
  · intro i ev c h hev huses
    rcases runDisjoint_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
      cases huses
    · cases heq
      cases huses
  · intro f g base gen hf hg
    exact False.elim (runDisjoint_noEnds f base gen hf)
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb
    rcases runDisjoint_allocAt a base size1 gen o1 l1 k1 p1 ha with ⟨rfl, hb1, hg1⟩ | ⟨rfl, hb1, hg1⟩ <;>
      rcases runDisjoint_allocAt b base size2 gen o2 l2 k2 p2 hb with ⟨rfl, hb2, hg2⟩ | ⟨rfl, hb2, hg2⟩ <;>
      omega

theorem runDisjoint_not_disjoint : ¬ Disjoint runDisjoint := by
  intro h
  have ha0 : runDisjoint.Created 0 0 10 0 0 0 CellKind.data 0 := ⟨0, 0, rfl⟩
  have ha1 : runDisjoint.Created 1 5 10 0 0 0 CellKind.data 0 := ⟨0, 0, rfl⟩
  have hdisj := h 0 1 0 10 0 0 0 CellKind.data 0 5 10 0 0 0 CellKind.data 0 ha0 ha1
    (by omega) (by omega) (by omega)
  rcases hdisj with ⟨f, hends, _⟩ | ⟨f, hends, _⟩
  · exact runDisjoint_noEnds f 0 0 hends
  · exact runDisjoint_noEnds f 5 0 hends

theorem runDisjoint_racefree : RaceFree runDisjoint := by
  intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj _ _ _ _
  rcases runDisjoint_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_current : Current runDisjoint := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hacc
    rcases runDisjoint_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c m ch r a hs
    rcases runDisjoint_event i _ hs with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c d h a hg
    rcases runDisjoint_event i _ hg with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_noleak : NoLeak runDisjoint := by
  intro i c h hev hholds
  rcases runDisjoint_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_confined : Confined runDisjoint := by
  intro i c d h a hgr
  rcases runDisjoint_event i _ hgr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_rightsshrink : RightsShrink runDisjoint := by
  intro i c h r hpr
  rcases runDisjoint_event i _ hpr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_lockdiscipline : LockDiscipline runDisjoint := by
  refine ⟨?_, ?_⟩
  · intro i c l rank hacq
    rcases runDisjoint_event i _ hacq with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c l hrel
    rcases runDisjoint_event i _ hrel with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_askprovenance : AskProvenance runDisjoint := by
  intro i c m hrecv
  rcases runDisjoint_event i _ hrecv with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_devicephase : DevicePhase runDisjoint := by
  intro i c dev phase hdev
  rcases runDisjoint_event i _ hdev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_activeonly : ActiveOnly runDisjoint := by
  intro i e hev hin
  obtain ⟨s, hpo, hshape, _⟩ := hin
  rcases hshape with h | ⟨k, h⟩
  · have hcl : (s = 0 ∧ (Ev.suspend e.ctx) = Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) ∨ (s = 1 ∧ (Ev.suspend e.ctx) = Ev.alloc 0 5 10 0 0 0 CellKind.data 0 0) := (runDisjoint_event s (Ev.suspend e.ctx) h)
    rcases hcl with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · simp at heq
    · simp at heq
  · have hcl : (s = 0 ∧ (Ev.stopCore e.ctx k) = Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) ∨ (s = 1 ∧ (Ev.stopCore e.ctx k) = Ev.alloc 0 5 10 0 0 0 CellKind.data 0 0) := (runDisjoint_event s (Ev.stopCore e.ctx k) h)
    rcases hcl with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · simp at heq
    · simp at heq
theorem runDisjoint_crashconsistent : CrashConsistent runDisjoint := by
  intro i hc
  rcases runDisjoint_event i _ hc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_consttime : ConstTime runDisjoint 0 := by
  intro i c a b dur hct
  rcases runDisjoint_event i _ hct with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_barriercomplete : BarrierComplete runDisjoint := by
  refine ⟨fun i c g _ hbar => ?_, fun i c g _ hbar => ?_⟩
  all_goals
    rcases runDisjoint_event i _ hbar with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_jumpdeclared : JumpDeclared runDisjoint := by
  intro i c s hj
  rcases runDisjoint_event i _ hj with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_nodownflow : NoDownFlow runDisjoint := by
  intro i c m ch r a hs
  rcases runDisjoint_event i _ hs with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_cryptohygiene : CryptoHygiene runDisjoint := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hacc n size owner label purpose hcr
    rcases runDisjoint_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nonce purpose algo d hcr
    rcases runDisjoint_event i _ hcr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key dest hwr
    rcases runDisjoint_event i _ hwr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_erasure : Erasure runDisjoint := by
  intro i c d' hsw hdom n base size gen label kind purpose hcr hlab hhb
  rcases runDisjoint_event i _ hsw with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_takebackorder : TakeBackOrder runDisjoint := by
  intro i c h htb n size owner label kind purpose hcr hlab
  rcases runDisjoint_event i _ htb with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_budgetsmet : BudgetsMet runDisjoint (fun _ => none) := by
  intro d b hb
  change (none : Option Nat) = some b at hb
  cases hb

/-- Disjointness is independent: some run breaks it and satisfies all other guarantees. -/
theorem disjoint_independent :
    ∃ (x : Execution) (d : Nat) (budget : Nat → Option Nat),
      (∀ j, j < guaranteeCount → j ≠ 3 → (GuaranteeList x d budget)[j]!) ∧
      ¬ (GuaranteeList x d budget)[3]! := by
  refine ⟨runDisjoint, 0, fun _ => none, ?_, ?_⟩
  · intro j hj hne
    have hj22 : j < 22 := hj
    have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨
        j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨
        j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show runDisjoint.WellFormed
      exact runDisjoint_wf
    · show Spatial runDisjoint
      exact runDisjoint_spatial
    · show Temporal runDisjoint
      exact runDisjoint_temporal
    · show RaceFree runDisjoint
      exact runDisjoint_racefree
    · show Current runDisjoint
      exact runDisjoint_current
    · show NoLeak runDisjoint
      exact runDisjoint_noleak
    · show Confined runDisjoint
      exact runDisjoint_confined
    · show RightsShrink runDisjoint
      exact runDisjoint_rightsshrink
    · show LockDiscipline runDisjoint
      exact runDisjoint_lockdiscipline
    · show AskProvenance runDisjoint
      exact runDisjoint_askprovenance
    · show DevicePhase runDisjoint
      exact runDisjoint_devicephase
    · show ActiveOnly runDisjoint
      exact runDisjoint_activeonly
    · show CrashConsistent runDisjoint
      exact runDisjoint_crashconsistent
    · show ConstTime runDisjoint 0
      exact runDisjoint_consttime
    · show BarrierComplete runDisjoint
      exact runDisjoint_barriercomplete
    · show JumpDeclared runDisjoint
      exact runDisjoint_jumpdeclared
    · show NoDownFlow runDisjoint
      exact runDisjoint_nodownflow
    · show CryptoHygiene runDisjoint
      exact runDisjoint_cryptohygiene
    · show Erasure runDisjoint
      exact runDisjoint_erasure
    · show TakeBackOrder runDisjoint
      exact runDisjoint_takebackorder
    · show BudgetsMet runDisjoint (fun _ => none)
      exact runDisjoint_budgetsmet
  · show ¬ Disjoint runDisjoint
    exact runDisjoint_not_disjoint

end Gabbro.Core.Axiomatic
