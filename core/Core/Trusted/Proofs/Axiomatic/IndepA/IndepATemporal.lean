module

public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon
public import Core.Trusted.Proofs.Axiomatic.Extra.Defs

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
  Execution.ofList [Ev.erase 0 ⟨7, 3, true⟩] (fun _ => 0)

/-- Every event of the run is the single erase. -/
theorem runTemporal_event : ∀ i v, runTemporal.event i = some v →
    i = 0 ∧ v = Ev.erase 0 ⟨7, 3, true⟩ := by
  intro i v h
  have he : (([Ev.erase 0 ⟨7, 3, true⟩] : List Ev)[i]? = some v) := h
  have hlen : i < 1 := (List.getElem_of_getElem? he).1
  by_cases h0 : i = 0
  · subst h0
    have e0 : runTemporal.event 0 = some (Ev.erase 0 ⟨7, 3, true⟩) := rfl
    rw [e0] at h
    cases h
    exact (And.intro rfl rfl)
  · exfalso
    omega

/-- Synchronisation of the run goes forward (there is none). -/
theorem runTemporal_sw : ∀ i j, Sw runTemporal i j → i < j := by
  intro i j h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw, hr1, ha1, hrf⟩ := h
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hi
    cases heq
  · obtain ⟨hlt, _⟩ := h
    exact hlt
  · obtain ⟨c, c', d, e, _, hi, hj, _⟩ := h
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hi
    cases heq
  · obtain ⟨c, c', _shp, hi, hj⟩ := h
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hi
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
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hp.1
    cases heq
  · obtain ⟨_, _, _, _, _, hpdr⟩ := h
    exact hpdr.2.2.2.1
  · obtain ⟨_, _, _, _, _, _, _, _, hij, _⟩ := h
    exact hij
theorem runTemporal_wf : runTemporal.WellFormed := by
  have w := ofList_wf [Ev.erase 0 ⟨7, 3, true⟩] (fun _ => 0) runTemporal_sw
  exact w

theorem runTemporal_spatial : Spatial runTemporal := by
  refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ rfl⟩
  intro i h e a d hacc
  obtain ⟨rfl, heq⟩ := runTemporal_event i _ hacc
  cases heq
  · intro i h e hacc
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hacc
    cases heq

theorem runTemporal_not_temporal : ¬ Temporal runTemporal := by
  intro h
  obtain ⟨ht, _, _⟩ := h
  have huse := ht 0 (Ev.erase 0 ⟨7, 3, true⟩) 0 ⟨7, 3, true⟩ rfl (And.intro rfl rfl)
  obtain ⟨hholds, _⟩ | ⟨_, ⟨_, _, _, _, hf, _⟩, _⟩ := huse
  swap
  · cases hf
  obtain ⟨s, hbs, _, _⟩ := hholds
  have hlt := hb_forward_of (fun a b (hh : runTemporal.po a b) => hh.1) runTemporal_sw hbs
  omega

theorem runTemporal_disjoint : Disjoint runTemporal := by
  have hsize : ∀ a b s g o l k p, runTemporal.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, hev⟩ | ⟨c, dur, _, _, _, hev⟩ <;>
      obtain ⟨rfl, heq⟩ := runTemporal_event a _ hev <;> cases heq
  refine ⟨hsize, ?_⟩
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne _ _
  rcases ha with ⟨c, dur, _, _, hev⟩ | ⟨c, dur, _, _, _, hev⟩ <;>
    obtain ⟨rfl, heq⟩ := runTemporal_event a _ hev <;> cases heq

theorem runTemporal_racefree : RaceFree runTemporal := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj _ _ _ _
  obtain ⟨rfl, heq⟩ := runTemporal_event i _ hi
  cases heq
  · intro i j h e a d l w hh ee _ hdrain _ _ _
    obtain ⟨rfl, heq⟩ := runTemporal_event j _ hdrain
    cases heq
  · intro i j l w hh ee h e a d hdrain _ _ _
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hdrain
    cases heq
  · intro i j h e a d h' e' v w hi _ _ _ _
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hi
    cases heq
  · intro i j h' e' v w h e a d hi _ _ _ _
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
  · intro i c d h a shp hg
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hg
    cases heq

theorem runTemporal_noleak : NoLeak runTemporal := by
  refine noLeak_of_held ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c h shp hev hholds
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hev
    cases heq
  · intro i c l r shp hev
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · obtain ⟨rfl, heq⟩ := runTemporal_event i _ hev; cases heq
    · obtain ⟨rfl, heq⟩ := runTemporal_event i _ hev; cases heq
  · intro i c d h shp hev hholds
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hev
    cases heq
  · intro i c d l r shp hev
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · obtain ⟨rfl, heq⟩ := runTemporal_event i _ hev; cases heq
    · obtain ⟨rfl, heq⟩ := runTemporal_event i _ hev; cases heq
  · intro i c₀ c hsx l r shp hev
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · obtain ⟨rfl, heq⟩ := runTemporal_event i _ hev; cases heq
    · obtain ⟨rfl, heq⟩ := runTemporal_event i _ hev; cases heq

theorem runTemporal_confined : Confined runTemporal := by
  intro i c d h a shp hgr
  obtain ⟨rfl, heq⟩ := runTemporal_event i _ hgr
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
  intro _ _ i c m _ _ hrecv
  obtain ⟨rfl, heq⟩ := runTemporal_event i _ hrecv
  cases heq

theorem runTemporal_consttime : ConstTime runTemporal (some 0) := by
  intro i c a b dur fa fb told n hct hn
  cases hn
  obtain ⟨rfl, heq⟩ := runTemporal_event i _ hct
  cases heq

theorem runTemporal_nodownflow : NoDownFlow runTemporal (fun ch => ch) := by
  intro i c m ch r a hs
  obtain ⟨rfl, heq⟩ := runTemporal_event i _ hs
  cases heq

theorem runTemporal_cryptohygiene : CryptoHygiene runTemporal := by
  refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩
  · intro i h e a d hacc n size owner label purpose hcr
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hacc
    cases heq
  · intro i c key nonce purpose algo d nf hcr
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hcr
    cases heq
  · intro i c key dest hwr
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hwr
    cases heq
  · intro i c a b dur fa fb told hct
    constructor <;> intro n size owner label purpose hc
    · obtain ⟨rfl, heq⟩ := runTemporal_event i _ hct
      cases heq
    · obtain ⟨rfl, heq⟩ := runTemporal_event i _ hct
      cases heq
  · intro i c key dest hi
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hi
    cases heq

  · intro i hi
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hi
    cases heq

  · intro i hi
    obtain ⟨rfl, heq⟩ := runTemporal_event i _ hi
    cases heq

theorem runTemporal_erasure : Erasure runTemporal (fun _ => false) := by
  refine ⟨fun i c d' shp hsw => ?_, fun i c d' shp hsw => ?_, fun i h hend => ?_, fun i h hend => ?_⟩
  · obtain ⟨rfl, heq⟩ := runTemporal_event i _ hsw
    cases heq
  · obtain ⟨rfl, heq⟩ := runTemporal_event i _ hsw
    cases heq
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩
    all_goals
      obtain ⟨rfl, heq⟩ := runTemporal_event i _ he
      cases heq
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩
    all_goals
      obtain ⟨rfl, heq⟩ := runTemporal_event i _ he
      cases heq

theorem runTemporal_budgetsmet : BudgetsMet runTemporal (fun _ => none) := by
  intro d b hb
  change (none : Option Nat) = some b at hb
  cases hb

/-- Temporal safety is independent: some run breaks it and satisfies all other guarantees. -/
theorem temporal_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 2 → (GuaranteeList runTemporal (fun ch => ch) (some 0) (fun _ => none) (fun _ => true) (fun _ => false) true)[j]!) ∧
    ¬ (GuaranteeList runTemporal (fun ch => ch) (some 0) (fun _ => none) (fun _ => true) (fun _ => false) true)[2]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj22 : j < 19 := hj
    have hdisj : j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · show LockDiscipline runTemporal
      exact runTemporal_lockdiscipline
    · show AskProvenance runTemporal
      exact runTemporal_askprovenance
    · show ConstTime runTemporal (some 0)
      exact runTemporal_consttime
    · show NoDownFlow runTemporal (fun ch => ch)
      exact runTemporal_nodownflow
    · show CryptoHygiene runTemporal
      exact runTemporal_cryptohygiene
    · show Erasure runTemporal (fun _ => false)
      exact runTemporal_erasure
    · show BudgetsMet runTemporal (fun _ => none)
      exact runTemporal_budgetsmet
    · show Required runTemporal
      exact required_ofList _ _ rfl
    · show CrashConsistent runTemporal (fun _ => true) true
      exact crash_ofList _ _ rfl
    · show LockExclusive runTemporal
      exact exclusive_ofList _ _ rfl
    · show ReadsFromReal runTemporal; exact readsFromReal_ofList _ _ rfl
  · show ¬ Temporal runTemporal
    exact runTemporal_not_temporal

theorem temporal_independent :
    ∃ (x : Execution) (d : Option Nat) (budget : Nat → Option Nat) (recover : (Nat → Nat) → Bool)
      (outside : Gabbro.Core.Ref.Ctx → Bool),
      (∀ j, j < guaranteeCount → j ≠ 2 → (GuaranteeList x (fun ch => ch) d budget recover outside true)[j]!) ∧
      ¬ (GuaranteeList x (fun ch => ch) d budget recover outside true)[2]! :=
  ⟨runTemporal, some 0, fun _ => none, fun _ => true, fun _ => false, temporal_independent_core⟩

end Gabbro.Core.Axiomatic
