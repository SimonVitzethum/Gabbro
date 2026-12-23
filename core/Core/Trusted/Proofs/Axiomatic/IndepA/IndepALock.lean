module

public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon
public import Core.Trusted.Proofs.Axiomatic.Extra.Defs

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
  Execution.ofList [Ev.lockRelease 0 7] (fun _ => 0)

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
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw, hr1, ha1, hrf⟩ := h
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hi
    cases heq
  · obtain ⟨hlt, _⟩ := h
    exact hlt
  · obtain ⟨c, c', d, e, _, hi, hj, _⟩ := h
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hi
    cases heq
  · obtain ⟨c, c', _shp, hi, hj⟩ := h
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hi
    cases heq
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
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hp.1
    cases heq
  · obtain ⟨_, _, _, _, _, hpdr⟩ := h
    exact hpdr.2.2.2.1
  · obtain ⟨_, _, _, _, _, _, _, _, hij, _⟩ := h
    exact hij
theorem runLockDiscipline_wf : runLockDiscipline.WellFormed := by
  have w := ofList_wf [Ev.lockRelease 0 7] (fun _ => 0) runLockDiscipline_sw
  exact w

/-- Happens-before of the run goes forward in the index. -/
theorem runLockDiscipline_fwd : ∀ i j, Hb runLockDiscipline i j → i < j := by
  intro i j h
  exact hb_forward_of (fun a b (hh : runLockDiscipline.po a b) => hh.1) runLockDiscipline_sw h

theorem runLockDiscipline_spatial : Spatial runLockDiscipline := by
  refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ rfl⟩
  intro i h e a d hacc
  obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hacc
  cases heq
  · intro i h e hacc
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hacc
    cases heq

theorem runLockDiscipline_temporal : Temporal runLockDiscipline := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro i ev c h hev huses
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hev
    cases heq
    cases huses
  · intro i c key dest hev
    rcases runLockDiscipline_event i _ hev with ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases runLockDiscipline_event i _ hev with ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf hg
    rcases hf with ⟨c, h, d, shp, hev, _, _⟩ | ⟨c, h, shp, hev, _, _⟩ | ⟨c, h, shp, hev, _, _⟩
    · obtain ⟨rfl, heq⟩ := runLockDiscipline_event f _ hev
      cases heq
    · obtain ⟨rfl, heq⟩ := runLockDiscipline_event f _ hev
      cases heq
    · obtain ⟨rfl, heq⟩ := runLockDiscipline_event f _ hev
      cases heq
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb
    rcases ha with ⟨c, dur, _, _, hev⟩ | ⟨c, dur, _, _, _, hev⟩ <;>
      obtain ⟨rfl, heq⟩ := runLockDiscipline_event a _ hev <;> cases heq
  · intro i l w h e hi _
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hi
    cases heq
  · intro i l hi
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hi
    cases heq
  · intro i h e v hi
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hi
    cases heq
  · intro i h e v w hi _
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hi
    cases heq

theorem runLockDiscipline_disjoint : Disjoint runLockDiscipline := by
  have hsize : ∀ a b s g o l k p, runLockDiscipline.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, hev⟩ | ⟨c, dur, _, _, _, hev⟩ <;>
      obtain ⟨rfl, heq⟩ := runLockDiscipline_event a _ hev <;> cases heq
  refine ⟨hsize, ?_⟩
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne _ _
  rcases ha with ⟨c, dur, _, _, hev⟩ | ⟨c, dur, _, _, _, hev⟩ <;>
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event a _ hev <;> cases heq

theorem runLockDiscipline_racefree : RaceFree runLockDiscipline := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj _ _ _ _
  obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hi
  cases heq
  · intro i j h e a d l w hh ee _ hdrain _ _ _
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event j _ hdrain
    cases heq
  · intro i j l w hh ee h e a d hdrain _ _ _
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hdrain
    cases heq
  · intro i j h e a d h' e' v w hi _ _ _ _
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hi
    cases heq
  · intro i j h' e' v w h e a d hi _ _ _ _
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
  · intro i c d h a shp hg
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hg
    cases heq

theorem runLockDiscipline_noleak : NoLeak runLockDiscipline := by
  refine noLeak_of_held ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c h shp hev hholds
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hev
    cases heq
  · intro i c l r shp hev
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hev; cases heq
    · obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hev; cases heq
  · intro i c d h shp hev hholds
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hev
    cases heq
  · intro i c d l r shp hev
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hev; cases heq
    · obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hev; cases heq
  · intro i c₀ c hsx l r shp hev
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hev; cases heq
    · obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hev; cases heq

theorem runLockDiscipline_confined : Confined runLockDiscipline := by
  intro i c d h a shp hgr
  obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hgr
  cases heq

theorem runLockDiscipline_not_lockdiscipline : ¬ LockDiscipline runLockDiscipline := by
  intro h
  obtain ⟨_, hrel⟩ := h
  have hholds := hrel 0 0 7 rfl
  obtain ⟨s, rank, hpo, _, _⟩ := hholds
  have hlt := runLockDiscipline_fwd _ _ (Hb.po hpo)
  omega

theorem runLockDiscipline_askprovenance : AskProvenance runLockDiscipline := by
  intro _ _ i c m _ _ hrecv
  obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hrecv
  cases heq

theorem runLockDiscipline_consttime : ConstTime runLockDiscipline (some 0) := by
  intro i c a b dur fa fb told n hct hn
  cases hn
  obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hct
  cases heq

theorem runLockDiscipline_nodownflow : NoDownFlow runLockDiscipline (fun ch => ch) := by
  intro i c m ch r a hs
  obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hs
  cases heq

theorem runLockDiscipline_cryptohygiene : CryptoHygiene runLockDiscipline := by
  refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩
  · intro i h e a d hacc n size owner label purpose hcr
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hacc
    cases heq
  · intro i c key nonce purpose algo d nf hcr
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hcr
    cases heq
  · intro i c key dest hwr
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hwr
    cases heq
  · intro i c a b dur fa fb told hct
    constructor <;> intro n size owner label purpose hc
    · obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hct
      cases heq
    · obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hct
      cases heq
  · intro i c key dest hi
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hi
    cases heq

  · intro i hi
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hi
    cases heq

  · intro i hi
    obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hi
    cases heq

theorem runLockDiscipline_erasure : Erasure runLockDiscipline (fun _ => false) := by
  refine ⟨fun i c d' shp hsw => ?_, fun i c d' shp hsw => ?_, fun i h hend => ?_, fun i h hend => ?_⟩
  · obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hsw
    cases heq
  · obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ hsw
    cases heq
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩
    all_goals
      obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ he
      cases heq
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩
    all_goals
      obtain ⟨rfl, heq⟩ := runLockDiscipline_event i _ he
      cases heq

theorem runLockDiscipline_budgetsmet : BudgetsMet runLockDiscipline (fun _ => none) := by
  intro d b hb
  change (none : Option Nat) = some b at hb
  cases hb

/-- Lock discipline is independent: some run breaks it and satisfies all other guarantees. -/
theorem lockdiscipline_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 8 → (GuaranteeList runLockDiscipline (fun ch => ch) (some 0) (fun _ => none) (fun _ => true) (fun _ => false) true)[j]!) ∧
    ¬ (GuaranteeList runLockDiscipline (fun ch => ch) (some 0) (fun _ => none) (fun _ => true) (fun _ => false) true)[8]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj22 : j < 19 := hj
    have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · show AskProvenance runLockDiscipline
      exact runLockDiscipline_askprovenance
    · show ConstTime runLockDiscipline (some 0)
      exact runLockDiscipline_consttime
    · show NoDownFlow runLockDiscipline (fun ch => ch)
      exact runLockDiscipline_nodownflow
    · show CryptoHygiene runLockDiscipline
      exact runLockDiscipline_cryptohygiene
    · show Erasure runLockDiscipline (fun _ => false)
      exact runLockDiscipline_erasure
    · show BudgetsMet runLockDiscipline (fun _ => none)
      exact runLockDiscipline_budgetsmet
    · show Required runLockDiscipline
      exact required_ofList _ _ rfl
    · show CrashConsistent runLockDiscipline (fun _ => true) true
      exact crash_ofList _ _ rfl
    · show LockExclusive runLockDiscipline
      exact exclusive_ofList _ _ rfl
    · show ReadsFromReal runLockDiscipline; exact readsFromReal_ofList _ _ rfl
  · show ¬ LockDiscipline runLockDiscipline
    exact runLockDiscipline_not_lockdiscipline

theorem lockdiscipline_independent :
    ∃ (x : Execution) (d : Option Nat) (budget : Nat → Option Nat) (recover : (Nat → Nat) → Bool)
      (outside : Gabbro.Core.Ref.Ctx → Bool),
      (∀ j, j < guaranteeCount → j ≠ 8 → (GuaranteeList x (fun ch => ch) d budget recover outside true)[j]!) ∧
      ¬ (GuaranteeList x (fun ch => ch) d budget recover outside true)[8]! :=
  ⟨runLockDiscipline, some 0, fun _ => none, fun _ => true, fun _ => false, lockdiscipline_independent_core⟩

end Gabbro.Core.Axiomatic
