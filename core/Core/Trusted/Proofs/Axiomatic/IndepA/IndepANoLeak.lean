module

public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon

/-
  No-leak and confinement are independent. Ending a context while it holds a handle breaks
  no-leak (the cell never ends); a lone grant breaks confinement (the granter holds nothing).
  Both runs are tiny and satisfy every other single-run guarantee vacuously.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The run that breaks no-leak alone: an allocation, then the end of its context. -/
def runNoLeak : Execution :=
  Execution.ofList
    [Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0,
     Ev.endCtx 0]
    (fun _ => 0) (fun _ => [])

/-- Every event of the run is the allocation or the end of the context. -/
theorem runNoLeak_event : ∀ i v, runNoLeak.event i = some v →
    (i = 0 ∧ v = Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) ∨
    (i = 1 ∧ v = Ev.endCtx 0) := by
  intro i v h
  have he : (([Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0,
    Ev.endCtx 0] : List Ev)[i]? = some v) := h
  have hlen : i < 2 := (List.getElem_of_getElem? he).1
  by_cases h0 : i = 0
  · subst h0
    have e0 : runNoLeak.event 0 =
        some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) := rfl
    rw [e0] at h
    cases h
    exact Or.inl (And.intro rfl rfl)
  · by_cases h1 : i = 1
    · subst h1
      have e1 : runNoLeak.event 1 = some (Ev.endCtx 0) := rfl
      rw [e1] at h
      cases h
      exact Or.inr (And.intro rfl rfl)
    · exfalso
      omega

/-- No cell ever ends in the run. -/
theorem runNoLeak_noEnds : ∀ f base gen, ¬ runNoLeak.Ends f base gen := by
  intro f base gen hends
  rcases hends with ⟨c, h, d, hev, _, _⟩ | ⟨c, h, hev, _, _⟩ | ⟨c, h, hev, _, _⟩ | ⟨c, h, hev, _, _⟩
  · rcases runNoLeak_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases runNoLeak_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases runNoLeak_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases runNoLeak_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

/-- The only created cell of the run is the allocation at index zero. -/
theorem runNoLeak_allocAt : ∀ a base size gen owner label kind purpose,
    runNoLeak.Created a base size gen owner label kind purpose →
    a = 0 ∧ base = 0 ∧ gen = 0 := by
  intro a base size gen owner label kind purpose hcr
  obtain ⟨c, dur, hev⟩ := hcr
  rcases runNoLeak_event a _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · cases heq
    exact ⟨rfl, rfl, rfl⟩
  · cases heq

/-- Synchronisation of the run goes forward. -/
theorem runNoLeak_sw : ∀ i j, Sw runNoLeak i j → i < j := by
  intro i j h
  rcases h with h | h | h | h | h
  · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw, hr1, ha1, hrf⟩ := h
    rcases runNoLeak_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · obtain ⟨hlt, _⟩ := h
    exact hlt
  · obtain ⟨c, c', d, e, hi, hj, _⟩ := h
    rcases runNoLeak_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · obtain ⟨c, c', hi, hj⟩ := h
    rcases runNoLeak_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
      rcases runNoLeak_event j _ hj with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩
      · cases heq2
      · cases heq2
  · obtain ⟨c, c', m, q, hi, hj, _⟩ := h
    rcases runNoLeak_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_wf : runNoLeak.WellFormed := by
  have w := ofList_wf
    [Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0,
     Ev.endCtx 0]
    (fun _ => 0) (fun _ => []) runNoLeak_sw
  exact w

/-- Happens-before of the run goes forward in the index. -/
theorem runNoLeak_fwd : ∀ i j, Hb runNoLeak i j → i < j := by
  intro i j h
  exact hb_forward_of (fun a b (hh : runNoLeak.po a b) => hh.1) runNoLeak_sw h

theorem runNoLeak_hb01 : Hb runNoLeak 0 1 := by
  have hpo : runNoLeak.po 0 1 := ofList_po_mk _ _ _ _ _ _ _ (by omega) rfl rfl rfl
  exact Hb.po hpo

theorem runNoLeak_spatial : Spatial runNoLeak := by
  intro i h e a d hacc
  rcases runNoLeak_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_temporal : Temporal runNoLeak := by
  refine ⟨?_, ?_, ?_⟩
  · intro i ev c h hev huses
    rcases runNoLeak_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
      cases huses
    · cases heq
      cases huses
  · intro f g base gen hf hg
    exact False.elim (runNoLeak_noEnds f base gen hf)
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb
    obtain ⟨rfl, _, _⟩ := runNoLeak_allocAt a base size1 gen o1 l1 k1 p1 ha
    obtain ⟨rfl, _, _⟩ := runNoLeak_allocAt b base size2 gen o2 l2 k2 p2 hb
    rfl
theorem runNoLeak_disjoint : Disjoint runNoLeak := by
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne _ _
  obtain ⟨rfl, _, _⟩ := runNoLeak_allocAt a b1 s1 g1 o1 l1 k1 p1 ha
  obtain ⟨rfl, _, _⟩ := runNoLeak_allocAt b b2 s2 g2 o2 l2 k2 p2 hb
  exact absurd rfl hne

theorem runNoLeak_racefree : RaceFree runNoLeak := by
  intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj _ _ _ _
  rcases runNoLeak_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_current : Current runNoLeak := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hacc
    rcases runNoLeak_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c m ch r a hs
    rcases runNoLeak_event i _ hs with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c d h a hg
    rcases runNoLeak_event i _ hg with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_not_noleak : ¬ NoLeak runNoLeak := by
  intro h
  have eAlloc : runNoLeak.event 0 =
      some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) := rfl
  have hg : Execution.Gives runNoLeak 0 ⟨0, 0, true, 5⟩ 0 := gives_alloc_of eAlloc rfl
  have hholds : runNoLeak.Holds 0 ⟨0, 0, true, 5⟩ 1 :=
    ⟨0, runNoLeak_hb01, hg, by
      intro l h1l h2l
      have l1 := runNoLeak_fwd _ _ h1l
      have l2 := runNoLeak_fwd _ _ h2l
      omega⟩
  have hend : runNoLeak.event 1 = some (Ev.endCtx 0) := rfl
  have hleak := h 1 0 ⟨0, 0, true, 5⟩ hend hholds
  obtain ⟨f, hends, _⟩ := hleak
  exact runNoLeak_noEnds f 0 0 hends

theorem runNoLeak_confined : Confined runNoLeak := by
  intro i c d h a hgr
  rcases runNoLeak_event i _ hgr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_rightsshrink : RightsShrink runNoLeak := by
  intro i c h r hpr
  rcases runNoLeak_event i _ hpr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_lockdiscipline : LockDiscipline runNoLeak := by
  refine ⟨?_, ?_⟩
  · intro i c l rank hacq
    rcases runNoLeak_event i _ hacq with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c l hrel
    rcases runNoLeak_event i _ hrel with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_askprovenance : AskProvenance runNoLeak := by
  intro i c m hrecv
  rcases runNoLeak_event i _ hrecv with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_devicephase : DevicePhase runNoLeak := by
  intro i c dev phase hdev
  rcases runNoLeak_event i _ hdev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_activeonly : ActiveOnly runNoLeak := by
  intro i e hev hin
  obtain ⟨s, hpo, hshape, _⟩ := hin
  rcases hshape with h | ⟨k, h⟩
  · have hcl : (s = 0 ∧ (Ev.suspend e.ctx) = Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) ∨ (s = 1 ∧ (Ev.suspend e.ctx) = Ev.endCtx 0) := (runNoLeak_event s (Ev.suspend e.ctx) h)
    rcases hcl with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · simp at heq
    · simp at heq
  · have hcl : (s = 0 ∧ (Ev.stopCore e.ctx k) = Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) ∨ (s = 1 ∧ (Ev.stopCore e.ctx k) = Ev.endCtx 0) := (runNoLeak_event s (Ev.stopCore e.ctx k) h)
    rcases hcl with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · simp at heq
    · simp at heq
theorem runNoLeak_crashconsistent : CrashConsistent runNoLeak := by
  intro i hc
  rcases runNoLeak_event i _ hc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_consttime : ConstTime runNoLeak 0 := by
  intro i c a b dur hct
  rcases runNoLeak_event i _ hct with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_barriercomplete : BarrierComplete runNoLeak := by
  refine ⟨fun i c g _ hbar => ?_, fun i c g _ hbar => ?_⟩
  all_goals
    rcases runNoLeak_event i _ hbar with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_jumpdeclared : JumpDeclared runNoLeak := by
  intro i c s hj
  rcases runNoLeak_event i _ hj with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_nodownflow : NoDownFlow runNoLeak := by
  intro i c m ch r a hs
  rcases runNoLeak_event i _ hs with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_cryptohygiene : CryptoHygiene runNoLeak := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hacc n size owner label purpose hcr
    rcases runNoLeak_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nonce purpose algo d hcr
    rcases runNoLeak_event i _ hcr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key dest hwr
    rcases runNoLeak_event i _ hwr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_erasure : Erasure runNoLeak := by
  intro i c d' hsw hdom n base size gen label kind purpose hcr hlab hhb
  rcases runNoLeak_event i _ hsw with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_takebackorder : TakeBackOrder runNoLeak := by
  intro i c h htb n size owner label kind purpose hcr hlab
  rcases runNoLeak_event i _ htb with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_budgetsmet : BudgetsMet runNoLeak (fun _ => none) := by
  intro d b hb
  change (none : Option Nat) = some b at hb
  cases hb

/-- No-leak is independent: some run breaks it and satisfies all other guarantees. -/
theorem noleak_independent :
    ∃ (x : Execution) (d : Nat) (budget : Nat → Option Nat),
      (∀ j, j < guaranteeCount → j ≠ 6 → (GuaranteeList x d budget)[j]!) ∧
      ¬ (GuaranteeList x d budget)[6]! := by
  refine ⟨runNoLeak, 0, fun _ => none, ?_, ?_⟩
  · intro j hj hne
    have hj22 : j < 22 := hj
    have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 7 ∨ j = 8 ∨
        j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨
        j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show runNoLeak.WellFormed
      exact runNoLeak_wf
    · show Spatial runNoLeak
      exact runNoLeak_spatial
    · show Temporal runNoLeak
      exact runNoLeak_temporal
    · show Disjoint runNoLeak
      exact runNoLeak_disjoint
    · show RaceFree runNoLeak
      exact runNoLeak_racefree
    · show Current runNoLeak
      exact runNoLeak_current
    · show Confined runNoLeak
      exact runNoLeak_confined
    · show RightsShrink runNoLeak
      exact runNoLeak_rightsshrink
    · show LockDiscipline runNoLeak
      exact runNoLeak_lockdiscipline
    · show AskProvenance runNoLeak
      exact runNoLeak_askprovenance
    · show DevicePhase runNoLeak
      exact runNoLeak_devicephase
    · show ActiveOnly runNoLeak
      exact runNoLeak_activeonly
    · show CrashConsistent runNoLeak
      exact runNoLeak_crashconsistent
    · show ConstTime runNoLeak 0
      exact runNoLeak_consttime
    · show BarrierComplete runNoLeak
      exact runNoLeak_barriercomplete
    · show JumpDeclared runNoLeak
      exact runNoLeak_jumpdeclared
    · show NoDownFlow runNoLeak
      exact runNoLeak_nodownflow
    · show CryptoHygiene runNoLeak
      exact runNoLeak_cryptohygiene
    · show Erasure runNoLeak
      exact runNoLeak_erasure
    · show TakeBackOrder runNoLeak
      exact runNoLeak_takebackorder
    · show BudgetsMet runNoLeak (fun _ => none)
      exact runNoLeak_budgetsmet
  · show ¬ NoLeak runNoLeak
    exact runNoLeak_not_noleak


end Gabbro.Core.Axiomatic
