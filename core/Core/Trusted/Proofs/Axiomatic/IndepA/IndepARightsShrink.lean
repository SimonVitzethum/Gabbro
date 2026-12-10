module

public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon

/-
  Rights shrinking is independent: shrinking a handle to rights the context was never given
  breaks rights shrinking, while temporal safety and every other single-run guarantee hold.
  The allocation is made by context zero, which starts context one and grants it the low-rights
  handle, so the only handle context one ever holds is the granted one; no held handle covers the
  new rights. The grant hands happens-before to the shrink.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The run that breaks rights shrinking alone: a granted handle shrunk beyond its rights. -/
def runRightsShrink : Execution :=
  Execution.ofList
    [Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => none),
     Ev.spawn 0 1 0,
     Ev.grant 0 1 ⟨0, 0, true, 0⟩ none,
     Ev.protect 1 ⟨0, 0, true, 0⟩ 1]
    (fun _ => 0)

/-- Every event of the run is one of the four listed events. -/
theorem runRightsShrink_event : ∀ i v, runRightsShrink.event i = some v →
    (i = 0 ∧ v = Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => none)) ∨
    (i = 1 ∧ v = Ev.spawn 0 1 0) ∨
    (i = 2 ∧ v = Ev.grant 0 1 ⟨0, 0, true, 0⟩ none) ∨
    (i = 3 ∧ v = Ev.protect 1 ⟨0, 0, true, 0⟩ 1) := by
  intro i v h
  have he : (([Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => none),
    Ev.spawn 0 1 0,
    Ev.grant 0 1 ⟨0, 0, true, 0⟩ none,
    Ev.protect 1 ⟨0, 0, true, 0⟩ 1] : List Ev)[i]? = some v) := h
  have hlen : i < 4 := (List.getElem_of_getElem? he).1
  by_cases h0 : i = 0
  · subst h0
    have e0 : runRightsShrink.event 0 =
        some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => none)) := rfl
    rw [e0] at h
    cases h
    exact Or.inl (And.intro rfl rfl)
  · by_cases h1 : i = 1
    · subst h1
      have e1 : runRightsShrink.event 1 = some (Ev.spawn 0 1 0) := rfl
      rw [e1] at h
      cases h
      exact Or.inr (Or.inl (And.intro rfl rfl))
    · by_cases h2 : i = 2
      · subst h2
        have e2 : runRightsShrink.event 2 =
            some (Ev.grant 0 1 ⟨0, 0, true, 0⟩ none) := rfl
        rw [e2] at h
        cases h
        exact Or.inr (Or.inr (Or.inl (And.intro rfl rfl)))
      · by_cases h3 : i = 3
        · subst h3
          have e3 : runRightsShrink.event 3 =
              some (Ev.protect 1 ⟨0, 0, true, 0⟩ 1) := rfl
          rw [e3] at h
          cases h
          exact Or.inr (Or.inr (Or.inr (And.intro rfl rfl)))
        · exfalso
          omega

/-- No cell ever ends in the run. -/
theorem runRightsShrink_noEnds : ∀ f base gen, ¬ runRightsShrink.Ends f base gen := by
  intro f base gen hends
  rcases hends with ⟨c, h, d, hev, _, _⟩ | ⟨c, h, hev, _, _⟩ | ⟨c, h, hev, _, _⟩
  · rcases runRightsShrink_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases runRightsShrink_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases runRightsShrink_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

/-- The only created cell of the run is the allocation at index zero. -/
theorem runRightsShrink_allocAt : ∀ a base size gen owner label kind purpose,
    runRightsShrink.Created a base size gen owner label kind purpose →
    a = 0 ∧ base = 0 ∧ gen = 0 := by
  intro a base size gen owner label kind purpose hcr
  obtain ⟨c, dur, _, hev⟩ := hcr
  rcases runRightsShrink_event a _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · cases heq
    exact ⟨rfl, rfl, rfl⟩
  · cases heq
  · cases heq
  · cases heq

/-- Synchronisation of the run goes forward. -/
theorem runRightsShrink_sw : ∀ i j, Sw runRightsShrink i j → i < j := by
  intro i j h
  rcases h with h | h | h | h | h
  · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw, hr1, ha1, hrf⟩ := h
    rcases runRightsShrink_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · obtain ⟨hlt, _⟩ := h
    exact hlt
  · obtain ⟨c, c', d, e, _, hi, hj, hctx, _⟩ := h
    rcases runRightsShrink_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
      rcases runRightsShrink_event j _ hj with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ |
        ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩
      · cases heq2
        cases hctx
      · cases heq2
        cases hctx
      · cases heq2
        cases hctx
      · cases heq2
        omega
    · cases heq
    · cases heq
  · obtain ⟨c, c', hi, hj⟩ := h
    rcases runRightsShrink_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · exact h.1
theorem runRightsShrink_wf : runRightsShrink.WellFormed := by
  have w := ofList_wf
    [Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => none),
     Ev.spawn 0 1 0,
     Ev.grant 0 1 ⟨0, 0, true, 0⟩ none,
     Ev.protect 1 ⟨0, 0, true, 0⟩ 1]
    (fun _ => 0) runRightsShrink_sw
  exact w

/-- Happens-before of the run goes forward in the index. -/
theorem runRightsShrink_fwd : ∀ i j, Hb runRightsShrink i j → i < j := by
  intro i j h
  exact hb_forward_of (fun a b (hh : runRightsShrink.po a b) => hh.1) runRightsShrink_sw h

theorem runRightsShrink_hb01 : Hb runRightsShrink 0 1 := by
  have hpo : runRightsShrink.po 0 1 := ofList_po_mk _ _ _ _ _ _ (by omega) rfl rfl rfl rfl rfl
  exact Hb.po hpo

theorem runRightsShrink_hb12 : Hb runRightsShrink 1 2 := by
  have hpo : runRightsShrink.po 1 2 := ofList_po_mk _ _ _ _ _ _ (by omega) rfl rfl rfl rfl rfl
  exact Hb.po hpo

/-- The grant hands happens-before to the shrink of the receiving context. -/
theorem runRightsShrink_hb23 : Hb runRightsShrink 2 3 :=
  Hb.sw (Or.inr (Or.inl ⟨by omega, Or.inr (Or.inr (Or.inl ⟨0, 1, ⟨0, 0, true, 0⟩, none, _, rfl, rfl, rfl⟩))⟩))

theorem runRightsShrink_hb03 : Hb runRightsShrink 0 3 :=
  Hb.trans runRightsShrink_hb01 (Hb.trans runRightsShrink_hb12 runRightsShrink_hb23)

theorem runRightsShrink_spatial : Spatial runRightsShrink := by
  refine ⟨?_, spatialCompare_ofList _ _ rfl⟩
  intro i h e a d hacc
  rcases runRightsShrink_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRightsShrink_temporal : Temporal runRightsShrink := by
  refine ⟨?_, ?_, ?_⟩
  · intro i ev c h hev huses
    rcases runRightsShrink_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
      cases huses
    · cases heq
      cases huses
    · cases heq
      cases huses
    · cases heq
      obtain ⟨rfl, hctx⟩ := huses
      subst hctx
      refine ⟨?_, ?_⟩
      · have eGrant : runRightsShrink.event 2 =
            some (Ev.grant 0 1 ⟨0, 0, true, 0⟩ none) := rfl
        have hg : Execution.Gives runRightsShrink 1 ⟨0, 0, true, 0⟩ 2 := gives_grant_of eGrant
        refine ⟨2, runRightsShrink_hb23, hg, ?_⟩
        intro l h1l h2l
        have l1 := runRightsShrink_fwd _ _ h1l
        have l2 := runRightsShrink_fwd _ _ h2l
        omega
      · have eAlloc : runRightsShrink.event 0 =
            some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => none)) := rfl
        have hc : Execution.Created runRightsShrink 0 0 10 0 0 0 CellKind.data 0 :=
          created_of eAlloc
        refine ⟨0, 10, 0, 0, CellKind.data, 0, hc,
          runRightsShrink_hb03, noCrashBetween_ofList rfl, ?_⟩
        intro f hf
        exact False.elim (runRightsShrink_noEnds f 0 0 hf)
  · intro f g base gen hf hg
    exact False.elim (runRightsShrink_noEnds f base gen hf)
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb
    obtain ⟨rfl, _, _⟩ := runRightsShrink_allocAt a base size1 gen o1 l1 k1 p1 ha
    obtain ⟨rfl, _, _⟩ := runRightsShrink_allocAt b base size2 gen o2 l2 k2 p2 hb
    rfl
theorem runRightsShrink_disjoint : Disjoint runRightsShrink := by
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne _ _
  obtain ⟨rfl, _, _⟩ := runRightsShrink_allocAt a b1 s1 g1 o1 l1 k1 p1 ha
  obtain ⟨rfl, _, _⟩ := runRightsShrink_allocAt b b2 s2 g2 o2 l2 k2 p2 hb
  exact absurd rfl hne

theorem runRightsShrink_racefree : RaceFree runRightsShrink := by
  intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj _ _ _ _
  rcases runRightsShrink_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRightsShrink_current : Current runRightsShrink := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hacc
    rcases runRightsShrink_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c m ch r a hs
    rcases runRightsShrink_event i _ hs with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c d h a hg
    rcases runRightsShrink_event i _ hg with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq

theorem runRightsShrink_noleak : NoLeak runRightsShrink := by
  intro i c h hev hholds
  rcases runRightsShrink_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRightsShrink_confined : Confined runRightsShrink := by
  intro i c d h a hgr
  rcases runRightsShrink_event i _ hgr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · cases heq
  · cases heq
  · cases heq
    refine ⟨?_, ?_⟩
    · have eAlloc : runRightsShrink.event 0 =
          some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => none)) := rfl
      have hg : Execution.Gives runRightsShrink 0 ⟨0, 0, true, 0⟩ 0 :=
        gives_alloc_of eAlloc rfl rfl
      refine ⟨0, Hb.trans runRightsShrink_hb01 runRightsShrink_hb12, hg, ?_⟩
      intro l h1l h2l
      have l1 := runRightsShrink_fwd _ _ h1l
      have l2 := runRightsShrink_fwd _ _ h2l
      have hl : l = 1 := by omega
      subst hl
      intro hlos
      have e1eq : runRightsShrink.event 1 = some (Ev.spawn 0 1 0) := rfl
      rcases hlos with ⟨d, a, hev2⟩ | ⟨d, hev2⟩ | hev2 | hev2 | ⟨r, hev2⟩ | hev2 | hev2 | ⟨_, _, hev2⟩ <;>
        (rw [e1eq] at hev2; cases hev2)
    · have eAlloc : runRightsShrink.event 0 =
          some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => none)) := rfl
      have hc : Execution.Created runRightsShrink 0 0 10 0 0 0 CellKind.data 0 :=
        created_of eAlloc
      refine ⟨0, 10, 0, 0, CellKind.data, 0, hc,
        Hb.trans runRightsShrink_hb01 runRightsShrink_hb12, noCrashBetween_ofList rfl, ?_⟩
      intro f hf
      exact False.elim (runRightsShrink_noEnds f 0 0 hf)
  · cases heq

theorem runRightsShrink_not_rightsshrink : ¬ RightsShrink runRightsShrink := by
  intro h
  have hpr : runRightsShrink.event 3 = some (Ev.protect 1 ⟨0, 0, true, 0⟩ 1) := rfl
  have hex := h 3 1 ⟨0, 0, true, 0⟩ 1 hpr
  obtain ⟨h0, hholds, hb0, hg0, hland⟩ := hex
  obtain ⟨s, hbs, hgives, _⟩ := hholds
  have hlt := runRightsShrink_fwd _ _ hbs
  have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  have e0eq : runRightsShrink.event 0 =
      some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => none)) := rfl
  have e1eq : runRightsShrink.event 1 = some (Ev.spawn 0 1 0) := rfl
  have e2eq : runRightsShrink.event 2 =
      some (Ev.grant 0 1 ⟨0, 0, true, 0⟩ none) := rfl
  rcases hs with rfl | rfl | rfl
  · rcases hgives with ⟨size, owner, label, kind, purpose, dur, _, hev, _⟩ |
      ⟨d, a, hev⟩ | ⟨d, hev⟩ | ⟨h0', hev, _, _, _⟩ | ⟨_, _, hev, _⟩
    · rw [e0eq] at hev
      cases hev
    · rw [e0eq] at hev
      cases hev
    · rw [e0eq] at hev
      cases hev
    · rw [e0eq] at hev
      cases hev
    · rw [e0eq] at hev
      cases hev
  · rcases hgives with ⟨size, owner, label, kind, purpose, dur, _, hev, _⟩ |
      ⟨d, a, hev⟩ | ⟨d, hev⟩ | ⟨h0', hev, _, _, _⟩ | ⟨_, _, hev, _⟩
    · rw [e1eq] at hev
      cases hev
    · rw [e1eq] at hev
      cases hev
    · rw [e1eq] at hev
      cases hev
    · rw [e1eq] at hev
      cases hev
    · rw [e1eq] at hev
      cases hev
  · rcases hgives with ⟨size, owner, label, kind, purpose, dur, _, hev, _⟩ |
      ⟨d, a, hev⟩ | ⟨d, hev⟩ | ⟨h0', hev, _, _, _⟩ | ⟨_, _, hev, _⟩
    · rw [e2eq] at hev
      cases hev
    · rw [e2eq] at hev
      cases hev
      have h10 : Nat.land 1 0 = 1 := hland
      have h00 : Nat.land 1 0 = 0 := rfl
      omega
    · rw [e2eq] at hev
      cases hev
    · rw [e2eq] at hev
      cases hev
    · rw [e2eq] at hev
      cases hev

theorem runRightsShrink_lockdiscipline : LockDiscipline runRightsShrink := by
  refine ⟨?_, ?_⟩
  · intro i c l rank hacq
    rcases runRightsShrink_event i _ hacq with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c l hrel
    rcases runRightsShrink_event i _ hrel with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRightsShrink_askprovenance : AskProvenance runRightsShrink := by
  intro _ _ i c m _ _ hrecv
  rcases runRightsShrink_event i _ hrecv with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRightsShrink_consttime : ConstTime runRightsShrink (some 0) := by
  intro i c a b dur fa fb n hct hn
  cases hn
  rcases runRightsShrink_event i _ hct with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRightsShrink_nodownflow : NoDownFlow runRightsShrink := by
  intro i c m ch r a hs
  rcases runRightsShrink_event i _ hs with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRightsShrink_cryptohygiene : CryptoHygiene runRightsShrink := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i h e a d hacc n size owner label purpose hcr
    rcases runRightsShrink_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nonce purpose algo d nf hcr
    rcases runRightsShrink_event i _ hcr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key dest hwr
    rcases runRightsShrink_event i _ hwr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c a b dur fa fb hct
    constructor <;> intro n size owner label purpose hc
    · rcases runRightsShrink_event i _ hct with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
        ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
    · rcases runRightsShrink_event i _ hct with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
        ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRightsShrink_erasure : Erasure runRightsShrink (fun _ => false) := by
  refine ⟨fun i c d' hsw => ?_, fun i c d' hsw => ?_⟩
  all_goals
    rcases runRightsShrink_event i _ hsw with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runRightsShrink_budgetsmet : BudgetsMet runRightsShrink (fun _ => none) := by
  intro d b hb
  change (none : Option Nat) = some b at hb
  cases hb

/-- Rights shrinking is independent: some run breaks it and satisfies all other guarantees. -/
theorem rightsshrink_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 8 → (GuaranteeList runRightsShrink (some 0) (fun _ => none) (fun _ => true) (fun _ => false))[j]!) ∧
    ¬ (GuaranteeList runRightsShrink (some 0) (fun _ => none) (fun _ => true) (fun _ => false))[8]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj22 : j < 20 := hj
    have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show runRightsShrink.WellFormed
      exact runRightsShrink_wf
    · show Spatial runRightsShrink
      exact runRightsShrink_spatial
    · show Temporal runRightsShrink
      exact runRightsShrink_temporal
    · show Disjoint runRightsShrink
      exact runRightsShrink_disjoint
    · show RaceFree runRightsShrink
      exact runRightsShrink_racefree
    · show Current runRightsShrink
      exact runRightsShrink_current
    · show NoLeak runRightsShrink
      exact runRightsShrink_noleak
    · show Confined runRightsShrink
      exact runRightsShrink_confined
    · show LockDiscipline runRightsShrink
      exact runRightsShrink_lockdiscipline
    · show AskProvenance runRightsShrink
      exact runRightsShrink_askprovenance
    · show ConstTime runRightsShrink (some 0)
      exact runRightsShrink_consttime
    · show NoDownFlow runRightsShrink
      exact runRightsShrink_nodownflow
    · show CryptoHygiene runRightsShrink
      exact runRightsShrink_cryptohygiene
    · show Erasure runRightsShrink (fun _ => false)
      exact runRightsShrink_erasure
    · show BudgetsMet runRightsShrink (fun _ => none)
      exact runRightsShrink_budgetsmet
    · show Required runRightsShrink
      exact required_ofList _ _ rfl
    · show CrashConsistent runRightsShrink (fun _ => true)
      exact crash_ofList _ _ rfl
    · show LockExclusive runRightsShrink
      exact exclusive_ofList _ _ rfl
    · show ReadsFromReal runRightsShrink; exact readsFromReal_ofList _ _ rfl
  · show ¬ RightsShrink runRightsShrink
    exact runRightsShrink_not_rightsshrink

theorem rightsshrink_independent :
    ∃ (x : Execution) (d : Option Nat) (budget : Nat → Option Nat) (recover : (Nat → Nat) → Bool)
      (outside : Gabbro.Core.Ref.Ctx → Bool),
      (∀ j, j < guaranteeCount → j ≠ 8 → (GuaranteeList x d budget recover outside)[j]!) ∧
      ¬ (GuaranteeList x d budget recover outside)[8]! :=
  ⟨runRightsShrink, some 0, fun _ => none, fun _ => true, fun _ => false, rightsshrink_independent_core⟩

end Gabbro.Core.Axiomatic
