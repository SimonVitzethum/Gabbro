module

public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon
public import Core.Trusted.Proofs.Axiomatic.Extra.Defs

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
  Execution.ofList [Ev.grant 0 0 ⟨0, 0, true⟩ none 0] (fun _ => 0)

/-- Every event of the run is the single grant. -/
theorem runConfined_event : ∀ i v, runConfined.event i = some v →
    i = 0 ∧ v = Ev.grant 0 0 ⟨0, 0, true⟩ none 0 := by
  intro i v h
  have he : (([Ev.grant 0 0 ⟨0, 0, true⟩ none 0] : List Ev)[i]? = some v) := h
  have hlen : i < 1 := (List.getElem_of_getElem? he).1
  by_cases h0 : i = 0
  · subst h0
    have e0 : runConfined.event 0 =
        some (Ev.grant 0 0 ⟨0, 0, true⟩ none 0) := rfl
    rw [e0] at h
    cases h
    exact (And.intro rfl rfl)
  · exfalso
    omega

/-- Synchronisation of the run goes forward (there is none). -/
theorem runConfined_sw : ∀ i j, Sw runConfined i j → i < j := by
  intro i j h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw, hr1, ha1, hrf⟩ := h
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hi
    cases heq
  · obtain ⟨hlt, _⟩ := h
    exact hlt
  · obtain ⟨c, c', d, e, _, hi, hj, _⟩ := h
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hi
    cases heq
  · obtain ⟨c, c', _shp, hi, hj⟩ := h
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hi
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
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hp.1
    cases heq
  · obtain ⟨_, _, _, _, _, hpdr⟩ := h
    exact hpdr.2.2.2.1
  · obtain ⟨_, _, _, _, _, _, _, _, hij, _⟩ := h
    exact hij
theorem runConfined_wf : runConfined.WellFormed := by
  have w := ofList_wf [Ev.grant 0 0 ⟨0, 0, true⟩ none 0] (fun _ => 0)
    runConfined_sw
  exact w

/-- Happens-before of the run goes forward in the index. -/
theorem runConfined_fwd : ∀ i j, Hb runConfined i j → i < j := by
  intro i j h
  exact hb_forward_of (fun a b (hh : runConfined.po a b) => hh.1) runConfined_sw h

theorem runConfined_spatial : Spatial runConfined := by
  refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ rfl⟩
  intro i h e a d hacc
  obtain ⟨rfl, heq⟩ := runConfined_event i _ hacc
  cases heq
  · intro i h e hacc
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hacc
    cases heq

theorem runConfined_temporal : Temporal runConfined := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro i ev c h hev huses
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hev
    cases heq
    cases huses
  · intro i c key dest hev
    rcases runConfined_event i _ hev with ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases runConfined_event i _ hev with ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf hg
    rcases hf with ⟨c, h, d, shp, hev, _, _⟩ | ⟨c, h, shp, hev, _, _⟩ | ⟨c, h, shp, hev, _, _⟩
    · obtain ⟨rfl, heq⟩ := runConfined_event f _ hev
      cases heq
    · obtain ⟨rfl, heq⟩ := runConfined_event f _ hev
      cases heq
    · obtain ⟨rfl, heq⟩ := runConfined_event f _ hev
      cases heq
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb
    rcases ha with ⟨c, dur, _, _, hev⟩ | ⟨c, dur, _, _, _, hev⟩ <;>
      obtain ⟨rfl, heq⟩ := runConfined_event a _ hev <;> cases heq
  · intro i l w h e hi _
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hi
    cases heq
  · intro i l hi
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hi
    cases heq
  · intro i h e v hi
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hi
    cases heq
  · intro i h e v w hi _
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hi
    cases heq

theorem runConfined_disjoint : Disjoint runConfined := by
  have hsize : ∀ a b s g o l k p, runConfined.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, hev⟩ | ⟨c, dur, _, _, _, hev⟩ <;>
      obtain ⟨rfl, heq⟩ := runConfined_event a _ hev <;> cases heq
  refine ⟨hsize, ?_⟩
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne _ _
  rcases ha with ⟨c, dur, _, _, hev⟩ | ⟨c, dur, _, _, _, hev⟩ <;>
    obtain ⟨rfl, heq⟩ := runConfined_event a _ hev <;> cases heq

theorem runConfined_racefree : RaceFree runConfined := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj _ _ _ _
  obtain ⟨rfl, heq⟩ := runConfined_event i _ hi
  cases heq
  · intro i j h e a d l w hh ee _ hdrain _ _ _
    obtain ⟨rfl, heq⟩ := runConfined_event j _ hdrain
    cases heq
  · intro i j l w hh ee h e a d hdrain _ _ _
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hdrain
    cases heq
  · intro i j h e a d h' e' v w hi _ _ _ _
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hi
    cases heq
  · intro i j h' e' v w h e a d hi _ _ _ _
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
  · intro i c d h a shp hg
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hg
    cases heq

theorem runConfined_noleak : NoLeak runConfined := by
  refine noLeak_of_held ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c h shp hev hholds
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hev
    cases heq
  · intro i c l r shp hev
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · obtain ⟨rfl, heq⟩ := runConfined_event i _ hev; cases heq
    · obtain ⟨rfl, heq⟩ := runConfined_event i _ hev; cases heq
  · intro i c d h shp hev hholds
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hev
    cases heq
  · intro i c d l r shp hev
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · obtain ⟨rfl, heq⟩ := runConfined_event i _ hev; cases heq
    · obtain ⟨rfl, heq⟩ := runConfined_event i _ hev; cases heq
  · intro i c₀ c hsx l r shp hev
    refine ⟨fun a ha => ?_, fun w hw => ?_⟩
    · obtain ⟨rfl, heq⟩ := runConfined_event i _ hev; cases heq
    · obtain ⟨rfl, heq⟩ := runConfined_event i _ hev; cases heq

theorem runConfined_not_confined : ¬ Confined runConfined := by
  intro h
  have hconf := h 0 0 0 ⟨0, 0, true⟩ none 0 rfl
  obtain ⟨hholds, _⟩ := hconf
  obtain ⟨s, hbs, _, _⟩ := hholds
  have hlt := runConfined_fwd _ _ hbs
  omega

theorem runConfined_lockdiscipline : LockDiscipline runConfined := by
  refine ⟨?_, ?_⟩
  · intro i c l rank hacq
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hacq
    cases heq
  · intro i c l hrel
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hrel
    cases heq

theorem runConfined_askprovenance : AskProvenance runConfined := by
  intro _ _ i c m _ _ hrecv
  obtain ⟨rfl, heq⟩ := runConfined_event i _ hrecv
  cases heq

theorem runConfined_consttime : ConstTime runConfined (some 0) := by
  intro i c a b dur fa fb told n hct hn
  cases hn
  obtain ⟨rfl, heq⟩ := runConfined_event i _ hct
  cases heq

theorem runConfined_nodownflow : NoDownFlow runConfined (fun ch => ch) := by
  intro i c m ch r a hs
  obtain ⟨rfl, heq⟩ := runConfined_event i _ hs
  cases heq

theorem runConfined_cryptohygiene : CryptoHygiene runConfined := by
  refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩
  · intro i h e a d hacc n size owner label purpose hcr
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hacc
    cases heq
  · intro i c key nonce purpose algo d nf hcr
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hcr
    cases heq
  · intro i c key dest hwr
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hwr
    cases heq
  · intro i c a b dur fa fb told hct
    constructor <;> intro n size owner label purpose hc
    · obtain ⟨rfl, heq⟩ := runConfined_event i _ hct
      cases heq
    · obtain ⟨rfl, heq⟩ := runConfined_event i _ hct
      cases heq
  · intro i c key dest hi
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hi
    cases heq

  · intro i hi
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hi
    cases heq

  · intro i hi
    obtain ⟨rfl, heq⟩ := runConfined_event i _ hi
    cases heq

theorem runConfined_erasure : Erasure runConfined (fun _ => false) := by
  refine ⟨fun i c d' shp hsw => ?_, fun i c d' shp hsw => ?_, fun i h hend => ?_, fun i h hend => ?_⟩
  · obtain ⟨rfl, heq⟩ := runConfined_event i _ hsw
    cases heq
  · obtain ⟨rfl, heq⟩ := runConfined_event i _ hsw
    cases heq
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩
    all_goals
      obtain ⟨rfl, heq⟩ := runConfined_event i _ he
      cases heq
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩
    all_goals
      obtain ⟨rfl, heq⟩ := runConfined_event i _ he
      cases heq

theorem runConfined_budgetsmet : BudgetsMet runConfined (fun _ => none) := by
  intro d b hb
  change (none : Option Nat) = some b at hb
  cases hb

/-- Confinement is independent: some run breaks it and satisfies all other guarantees. -/
theorem confined_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 7 → (GuaranteeList runConfined (fun ch => ch) (some 0) (fun _ => none) (fun _ => true) (fun _ => false) true)[j]!) ∧
    ¬ (GuaranteeList runConfined (fun ch => ch) (some 0) (fun _ => none) (fun _ => true) (fun _ => false) true)[7]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj22 : j < 19 := hj
    have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · show LockDiscipline runConfined
      exact runConfined_lockdiscipline
    · show AskProvenance runConfined
      exact runConfined_askprovenance
    · show ConstTime runConfined (some 0)
      exact runConfined_consttime
    · show NoDownFlow runConfined (fun ch => ch)
      exact runConfined_nodownflow
    · show CryptoHygiene runConfined
      exact runConfined_cryptohygiene
    · show Erasure runConfined (fun _ => false)
      exact runConfined_erasure
    · show BudgetsMet runConfined (fun _ => none)
      exact runConfined_budgetsmet
    · show Required runConfined
      exact required_ofList _ _ rfl
    · show CrashConsistent runConfined (fun _ => true) true
      exact crash_ofList _ _ rfl
    · show LockExclusive runConfined
      exact exclusive_ofList _ _ rfl
    · show ReadsFromReal runConfined; exact readsFromReal_ofList _ _ rfl
  · show ¬ Confined runConfined
    exact runConfined_not_confined

theorem confined_independent :
    ∃ (x : Execution) (d : Option Nat) (budget : Nat → Option Nat) (recover : (Nat → Nat) → Bool)
      (outside : Gabbro.Core.Ref.Ctx → Bool),
      (∀ j, j < guaranteeCount → j ≠ 7 → (GuaranteeList x (fun ch => ch) d budget recover outside true)[j]!) ∧
      ¬ (GuaranteeList x (fun ch => ch) d budget recover outside true)[7]! :=
  ⟨runConfined, some 0, fun _ => none, fun _ => true, fun _ => false, confined_independent_core⟩

end Gabbro.Core.Axiomatic
