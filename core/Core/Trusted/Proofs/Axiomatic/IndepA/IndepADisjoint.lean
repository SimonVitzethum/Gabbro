module

public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon
public import Core.Trusted.Proofs.Axiomatic.Extra.Defs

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
    [Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => none) 0,
     Ev.alloc 0 5 10 0 0 0 CellKind.data 0 0 (fun _ => none) 0]
    (fun _ => 0)

/-- Every event of the run is one of the two allocations. -/
theorem runDisjoint_event : ∀ i v, runDisjoint.event i = some v →
    (i = 0 ∧ v = Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => none) 0) ∨
    (i = 1 ∧ v = Ev.alloc 0 5 10 0 0 0 CellKind.data 0 0 (fun _ => none) 0) := by
  intro i v h
  have he : (([Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => none) 0,
    Ev.alloc 0 5 10 0 0 0 CellKind.data 0 0 (fun _ => none) 0] : List Ev)[i]? = some v) := h
  have hlen : i < 2 := (List.getElem_of_getElem? he).1
  by_cases h0 : i = 0
  · subst h0
    have e0 : runDisjoint.event 0 =
        some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => none) 0) := rfl
    rw [e0] at h
    cases h
    exact Or.inl (And.intro rfl rfl)
  · by_cases h1 : i = 1
    · subst h1
      have e1 : runDisjoint.event 1 =
          some (Ev.alloc 0 5 10 0 0 0 CellKind.data 0 0 (fun _ => none) 0) := rfl
      rw [e1] at h
      cases h
      exact Or.inr (And.intro rfl rfl)
    · exfalso
      omega

/-- No cell ever ends in the run. -/
theorem runDisjoint_noEnds : ∀ f base gen, ¬ runDisjoint.Ends f base gen := by
  intro f base gen hends
  rcases hends with ⟨c, h, d, shp, hev, _, _⟩ | ⟨c, h, shp, hev, _, _⟩ | ⟨c, h, shp, hev, _, _⟩
  · rcases runDisjoint_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases runDisjoint_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases runDisjoint_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

/-- Every created cell of the run is one of the two allocations. -/
theorem runDisjoint_allocAt : ∀ a base size gen owner label kind purpose,
    runDisjoint.Created a base size gen owner label kind purpose →
    (a = 0 ∧ base = 0 ∧ gen = 0) ∨ (a = 1 ∧ base = 5 ∧ gen = 0) := by
  intro a base size gen owner label kind purpose hcr
  rcases hcr with ⟨c, dur, _, _, hev⟩ | ⟨c, dur, _, _, _, hev⟩ <;>
    rcases runDisjoint_event a _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · cases heq
    exact Or.inl (And.intro rfl (And.intro rfl rfl))
  · cases heq
    exact Or.inr (And.intro rfl (And.intro rfl rfl))
  · cases heq
  · cases heq

/-- Synchronisation of the run goes forward (there is none). -/
theorem runDisjoint_sw : ∀ i j, Sw runDisjoint i j → i < j := by
  intro i j h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw, hr1, ha1, hrf⟩ := h
    rcases runDisjoint_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · obtain ⟨hlt, _⟩ := h
    exact hlt
  · obtain ⟨c, c', d, e, _, hi, hj, _⟩ := h
    rcases runDisjoint_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · obtain ⟨c, c', _shp, hi, hj⟩ := h
    rcases runDisjoint_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · exact h.1
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, hij, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, hp, -⟩ := h
    rcases runDisjoint_event i _ hp.1 with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · obtain ⟨_, _, _, _, _, hpdr⟩ := h
    exact hpdr.2.2.2.1
  · obtain ⟨_, _, _, _, _, _, _, _, hij, _⟩ := h
    exact hij
theorem runDisjoint_wf : runDisjoint.WellFormed := by
  have w := ofList_wf
    [Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => none) 0,
     Ev.alloc 0 5 10 0 0 0 CellKind.data 0 0 (fun _ => none) 0]
    (fun _ => 0) runDisjoint_sw
  exact w

theorem runDisjoint_spatial : Spatial runDisjoint := by
  refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ rfl⟩
  intro i h e a d hacc
  rcases runDisjoint_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e hacc
    rcases runDisjoint_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_temporal : Temporal runDisjoint := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro i ev c h hev huses
    rcases runDisjoint_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
      cases huses
    · cases heq
      cases huses
  · intro i c key dest hev
    rcases runDisjoint_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases runDisjoint_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf hg
    exact False.elim (runDisjoint_noEnds f base gen hf)
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb
    rcases runDisjoint_allocAt a base size1 gen o1 l1 k1 p1 ha with ⟨rfl, hb1, hg1⟩ | ⟨rfl, hb1, hg1⟩ <;>
      rcases runDisjoint_allocAt b base size2 gen o2 l2 k2 p2 hb with ⟨rfl, hb2, hg2⟩ | ⟨rfl, hb2, hg2⟩ <;>
      omega
  · intro i l w h e hi _
    rcases runDisjoint_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i l hi
    rcases runDisjoint_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v hi
    rcases runDisjoint_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v w hi _
    rcases runDisjoint_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_not_disjoint : ¬ Disjoint runDisjoint := by
  intro h
  have ha0 : runDisjoint.Created 0 0 10 0 0 0 CellKind.data 0 := Or.inl ⟨0, 0, _, _, rfl⟩
  have ha1 : runDisjoint.Created 1 5 10 0 0 0 CellKind.data 0 := Or.inl ⟨0, 0, _, _, rfl⟩
  have hdisj := h.2 0 1 0 10 0 0 0 CellKind.data 0 5 10 0 0 0 CellKind.data 0 ha0 ha1
    (by omega) (by omega) (by omega)
  obtain ⟨_, _, hdisj⟩ := hdisj
  rcases hdisj with ⟨f, hends, _⟩ | ⟨f, hends, _⟩ | hcr | hcr
  · obtain ⟨c, hh, d, hev, hb, hg⟩ := hends
    exact runDisjoint_noEnds f 0 0 (Or.inl ⟨c, hh, d, hev, hb, hg.1, hg.2, fun ⟨r, c, h, shp, _, hr, h1, h2⟩ =>
      runDisjoint_noEnds r 0 0 (Or.inr (Or.inr ⟨c, h, shp, hr, h1, h2⟩))⟩)
  · obtain ⟨c, hh, d, hev, hb, hg⟩ := hends
    exact runDisjoint_noEnds f 5 0 (Or.inl ⟨c, hh, d, hev, hb, hg.1, hg.2, fun ⟨r, c, h, shp, _, hr, h1, h2⟩ =>
      runDisjoint_noEnds r 5 0 (Or.inr (Or.inr ⟨c, h, shp, hr, h1, h2⟩))⟩)
  · exact noCrashBetween_ofList rfl hcr
  · exact noCrashBetween_ofList rfl hcr

theorem runDisjoint_racefree : RaceFree runDisjoint := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj _ _ _ _
  rcases runDisjoint_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

  · intro i j h e a d l w hh ee _ hdrain _ _ _
    rcases runDisjoint_event j _ hdrain with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i j l w hh ee h e a d hdrain _ _ _
    rcases runDisjoint_event i _ hdrain with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i j h e a d h' e' v w hi _ _ _ _
    rcases runDisjoint_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i j h' e' v w h e a d hi _ _ _ _
    rcases runDisjoint_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_current : Current runDisjoint := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hacc
    rcases runDisjoint_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c m ch r a hs
    rcases runDisjoint_event i _ hs with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c d h a shp hg
    rcases runDisjoint_event i _ hg with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_noleak : NoLeak runDisjoint := by
  refine noLeak_of_held ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c h shp hev hholds
    rcases runDisjoint_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c l r shp hev
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · rcases runDisjoint_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runDisjoint_event a _ ha with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2
    · rcases runDisjoint_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runDisjoint_event w _ hw with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2
  · intro i c d h shp hev hholds
    rcases runDisjoint_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c d l r shp hev
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · rcases runDisjoint_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runDisjoint_event a _ ha with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2
    · rcases runDisjoint_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runDisjoint_event w _ hw with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2
  · intro i c₀ c hsx l r shp hev
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · rcases runDisjoint_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runDisjoint_event a _ ha with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2
    · rcases runDisjoint_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> rcases runDisjoint_event w _ hw with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2

theorem runDisjoint_confined : Confined runDisjoint := by
  intro i c d h a shp hgr
  rcases runDisjoint_event i _ hgr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_lockdiscipline : LockDiscipline runDisjoint := by
  refine ⟨?_, ?_⟩
  · intro i c l rank hacq
    rcases runDisjoint_event i _ hacq with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c l hrel
    rcases runDisjoint_event i _ hrel with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_askprovenance : AskProvenance runDisjoint := by
  intro _ _ i c m _ _ hrecv
  rcases runDisjoint_event i _ hrecv with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_consttime : ConstTime runDisjoint (some 0) := by
  intro i c a b dur fa fb told n hct hn
  cases hn
  rcases runDisjoint_event i _ hct with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_nodownflow : NoDownFlow runDisjoint (fun ch => ch) := by
  intro i c m ch r a hs
  rcases runDisjoint_event i _ hs with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_cryptohygiene : CryptoHygiene runDisjoint := by
  refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩
  · intro i h e a d hacc n size owner label purpose hcr
    rcases runDisjoint_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nonce purpose algo d nf hcr
    rcases runDisjoint_event i _ hcr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key dest hwr
    rcases runDisjoint_event i _ hwr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c a b dur fa fb told hct
    constructor <;> intro n size owner label purpose hc
    · rcases runDisjoint_event i _ hct with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
    · rcases runDisjoint_event i _ hct with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key dest hi
    rcases runDisjoint_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

  · intro i hi
    rcases runDisjoint_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

  · intro i hi
    rcases runDisjoint_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_erasure : Erasure runDisjoint (fun _ => false) := by
  refine ⟨fun i c d' shp hsw => ?_, fun i c d' shp hsw => ?_, fun i h hend => ?_, fun i h hend => ?_⟩
  · rcases runDisjoint_event i _ hsw with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases runDisjoint_event i _ hsw with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
    rcases runDisjoint_event i _ he with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
    rcases runDisjoint_event i _ he with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runDisjoint_budgetsmet : BudgetsMet runDisjoint (fun _ => none) := by
  intro d b hb
  change (none : Option Nat) = some b at hb
  cases hb

/-- Disjointness is independent: some run breaks it and satisfies all other guarantees. -/
theorem disjoint_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 3 → (GuaranteeList runDisjoint (fun ch => ch) (some 0) (fun _ => none) (fun _ => true) (fun _ => false) true)[j]!) ∧
    ¬ (GuaranteeList runDisjoint (fun ch => ch) (some 0) (fun _ => none) (fun _ => true) (fun _ => false) true)[3]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj22 : j < 19 := hj
    have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · show LockDiscipline runDisjoint
      exact runDisjoint_lockdiscipline
    · show AskProvenance runDisjoint
      exact runDisjoint_askprovenance
    · show ConstTime runDisjoint (some 0)
      exact runDisjoint_consttime
    · show NoDownFlow runDisjoint (fun ch => ch)
      exact runDisjoint_nodownflow
    · show CryptoHygiene runDisjoint
      exact runDisjoint_cryptohygiene
    · show Erasure runDisjoint (fun _ => false)
      exact runDisjoint_erasure
    · show BudgetsMet runDisjoint (fun _ => none)
      exact runDisjoint_budgetsmet
    · show Required runDisjoint
      exact required_ofList _ _ rfl
    · show CrashConsistent runDisjoint (fun _ => true) true
      exact crash_ofList _ _ rfl
    · show LockExclusive runDisjoint
      exact exclusive_ofList _ _ rfl
    · show ReadsFromReal runDisjoint; exact readsFromReal_ofList _ _ rfl
  · show ¬ Disjoint runDisjoint
    exact runDisjoint_not_disjoint

theorem disjoint_independent :
    ∃ (x : Execution) (d : Option Nat) (budget : Nat → Option Nat) (recover : (Nat → Nat) → Bool)
      (outside : Gabbro.Core.Ref.Ctx → Bool),
      (∀ j, j < guaranteeCount → j ≠ 3 → (GuaranteeList x (fun ch => ch) d budget recover outside true)[j]!) ∧
      ¬ (GuaranteeList x (fun ch => ch) d budget recover outside true)[3]! :=
  ⟨runDisjoint, some 0, fun _ => none, fun _ => true, fun _ => false, disjoint_independent_core⟩

end Gabbro.Core.Axiomatic
