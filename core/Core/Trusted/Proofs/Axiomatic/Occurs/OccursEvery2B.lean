module

public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursEvery
import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursEvery2A


/- The device, drain and flush witness runs occur consistently, and every event occurs,
   split out of `OccursEvery` for size. -/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The one-event run of a copy-out. -/
def xCopyO : Execution := Execution.ofList [.copyOut 0 0] (fun _ => 0)

/-- The only event of the copy-out run is at index `0`. -/
theorem xCopyO_cases : ∀ i (e : Ev), xCopyO.event i = some e → i = 0 ∧ e = .copyOut 0 0 := by
  intro i e h
  have h' : ([.copyOut 0 0] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- The copy-out run is consistent. -/
theorem xCopyO_consistent : Consistent xCopyO (fun ch => ch) (some 0) (fun _ => none) (fun _ => true)
    (fun _ => false) true :=
  consistent_single_dev _ xCopyO_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun h => by cases h) (fun h => by cases h) rfl rfl rfl rfl rfl

/-- The one-event run of a physical observation. -/
def xPhysO : Execution := Execution.ofList [.physObs 0 0] (fun _ => 0)

/-- The only event of the physical-observation run is at index `0`. -/
theorem xPhysO_cases : ∀ i (e : Ev), xPhysO.event i = some e → i = 0 ∧ e = .physObs 0 0 := by
  intro i e h
  have h' : ([.physObs 0 0] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- The physical-observation run is consistent. -/
theorem xPhysO_consistent : Consistent xPhysO (fun ch => ch) (some 0) (fun _ => none) (fun _ => true)
    (fun _ => false) true :=
  consistent_single_dev _ xPhysO_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun h => by cases h) (fun h => by cases h) rfl rfl rfl rfl rfl



/-- The one-event run of an undeclared register read (row 24). -/
def xUndRR : Execution := Execution.ofList [.undRegRead 0 0 0] (fun _ => 0)

theorem xUndRR_cases : ∀ i (e : Ev), xUndRR.event i = some e → i = 0 ∧ e = .undRegRead 0 0 0 := by
  intro i e h
  have h' : ([.undRegRead 0 0 0] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

theorem xUndRR_consistent : Consistent xUndRR (fun ch => ch) (some 0) (fun _ => none) (fun _ => true)
    (fun _ => false) true :=
  consistent_single_dev _ xUndRR_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun h => by cases h) (fun h => by cases h) rfl rfl rfl rfl rfl

/-- The one-event run of a page aliasing (row 25). -/
def xAliasP : Execution := Execution.ofList [.aliasPage 0 1 1] (fun _ => 0)

theorem xAliasP_cases : ∀ i (e : Ev), xAliasP.event i = some e → i = 0 ∧ e = .aliasPage 0 1 1 := by
  intro i e h
  have h' : ([.aliasPage 0 1 1] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

theorem xAliasP_consistent : Consistent xAliasP (fun ch => ch) (some 0) (fun _ => none) (fun _ => true)
    (fun _ => false) true :=
  consistent_single_dev _ xAliasP_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun h => by cases h) (fun h => by cases h) rfl rfl rfl rfl rfl

/-- The one-event run of a physical control-flow trace (row 26). -/
def xPhysCF : Execution := Execution.ofList [.physObsCF 0 0 0] (fun _ => 0)

theorem xPhysCF_cases : ∀ i (e : Ev), xPhysCF.event i = some e → i = 0 ∧ e = .physObsCF 0 0 0 := by
  intro i e h
  have h' : ([.physObsCF 0 0 0] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

theorem xPhysCF_consistent : Consistent xPhysCF (fun ch => ch) (some 0) (fun _ => none) (fun _ => true)
    (fun _ => false) true :=
  consistent_single_dev _ xPhysCF_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun h => by cases h) (fun h => by cases h) rfl rfl rfl rfl rfl

/-- The one-event run of a wall-clock jump. -/
def xClockJ : Execution := Execution.ofList [.clockJump 0 0] (fun _ => 0)

theorem xClockJ_cases : ∀ i (e : Ev), xClockJ.event i = some e → i = 0 ∧ e = .clockJump 0 0 := by
  intro i e h
  have h' : ([.clockJump 0 0] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

theorem xClockJ_consistent : Consistent xClockJ (fun ch => ch) (some 0) (fun _ => none) (fun _ => true)
    (fun _ => false) true :=
  consistent_single_dev _ xClockJ_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun h => by cases h) (fun h => by cases h) rfl rfl rfl rfl rfl

/-- The one-event run of a partial device reset. -/
def xReset : Execution := Execution.ofList [.resetDev 0] (fun _ => 0)

theorem xReset_cases : ∀ i (e : Ev), xReset.event i = some e → i = 0 ∧ e = .resetDev 0 := by
  intro i e h
  have h' : ([.resetDev 0] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

theorem xReset_consistent : Consistent xReset (fun ch => ch) (some 0) (fun _ => none) (fun _ => true)
    (fun _ => false) true :=
  consistent_single_dev _ xReset_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun h => by cases h) (fun h => by cases h) rfl rfl rfl rfl rfl

/-- The one-event run of a glitch that also sets the address. -/
def xGlitchPc : Execution := Execution.ofList [.glitchPc 0 0 0 0 ⟨0, 0, true⟩ 0] (fun _ => 0)

theorem xGlitchPc_cases : ∀ i (e : Ev), xGlitchPc.event i = some e → i = 0 ∧ e = .glitchPc 0 0 0 0 ⟨0, 0, true⟩ 0 := by
  intro i e h
  have h' : ([.glitchPc 0 0 0 0 ⟨0, 0, true⟩ 0] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

theorem xGlitchPc_consistent : Consistent xGlitchPc (fun ch => ch) (some 0) (fun _ => none) (fun _ => true)
    (fun _ => false) true :=
  consistent_single_dev _ xGlitchPc_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun h => by cases h) (fun h => by cases h) rfl rfl rfl rfl rfl

/-- The one-event run of an unzeroed allocation. -/
def xFresh : Execution :=
  Execution.ofList [.allocFresh 0 0 1 0 0 0 .data 0 0 (fun _ => none) 0 (fun _ => 0)] (fun _ => 0)

/-- The only event of the unzeroed-allocation run is at index `0`. -/
theorem xFresh_cases : ∀ i (e : Ev), xFresh.event i = some e →
    i = 0 ∧ e = .allocFresh 0 0 1 0 0 0 .data 0 0 (fun _ => none) 0 (fun _ => 0) := by
  intro i e h
  have h' : ([.allocFresh 0 0 1 0 0 0 .data 0 0 (fun _ => none) 0 (fun _ => 0)] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- The unzeroed allocation synchronises with nothing. -/
theorem xFresh_noSw : ∀ i j, ¬ Sw xFresh i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj⟩ |
    ⟨c, c', _shp, hi, hj⟩ |
    ⟨_, ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩⟩ | ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, hn, hj⟩ | ⟨_, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, hi, _, _, _⟩
  · rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases h with ⟨_, ⟨_, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, hi, _, _⟩ | ⟨_, hi⟩ |
      ⟨_, _, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ | ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩⟩
    all_goals
      try rcases hi with hi | hi
    all_goals
      rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

  · rcases xFresh_cases _ _ hn.1 with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
/-- The unzeroed-allocation run is well formed. -/
theorem xFresh_wf : xFresh.WellFormed := ofList_wellFormed _ _ xFresh_noSw

/-- Spatial safety of the unzeroed-allocation run: it has no access and no comparison. -/
theorem xFresh_spatial : Spatial xFresh := by
  refine ⟨⟨?_, ?_⟩, fun i _ _ _ _ _ _ _ hi => by
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega⟩
  · intro i h e a d hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i h e hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Temporality of the unzeroed-allocation run: the unzeroed allocation uses no handle, ends no cell and
    creates none. -/
theorem xFresh_temporal : Temporal xFresh := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro i ev c h hev huses
    rcases xFresh_cases i ev hev with ⟨_, rfl⟩
    cases huses
  · intro i c key dest hev
    rcases xFresh_cases i _ hev with ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases xFresh_cases i _ hev with ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf hg
    simp only [Execution.Ends] at hf
    rcases hf with ⟨c, h, d, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
      rcases xFresh_cases _ _ heq with ⟨_, h2⟩ <;> cases h2
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    rcases hca with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases hcb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩ <;>
      rcases xFresh_cases a _ heq with ⟨ha0, heq⟩ <;>
      rcases xFresh_cases b _ heq' with ⟨hb0, heq'⟩ <;>
      cases heq <;> cases heq' <;> exact ha0.trans hb0.symm
  · intro i l w hh ee hi _
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i l hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v w hi _
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq

/-- Disjointness of the unzeroed-allocation run: it creates no cell. -/
theorem xFresh_disjoint : Disjoint xFresh := by
  have hsize : ∀ a b s g o l k p, xFresh.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases xFresh_cases _ _ heq with ⟨rfl, heq⟩ <;> cases heq <;> exact ⟨by omega, by omega⟩
  refine ⟨hsize, ?_⟩
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
  rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
    rcases hb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩ <;>
    rcases xFresh_cases _ _ heq with ⟨rfl, heq⟩ <;> rcases xFresh_cases _ _ heq' with ⟨rfl, heq'⟩ <;>
    cases heq <;> cases heq' <;> exact absurd rfl hne

/-- Race freedom of the unzeroed-allocation run: it has no access. -/
theorem xFresh_raceFree : RaceFree xFresh := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i j h e a d l w hh ee hi _ _ _ _
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i j l w hh ee h e a d _ hj _ _ _
    rcases xFresh_cases _ _ hj with ⟨_, heq⟩; cases heq
  · intro i j h e a d h' e' v w hi _ _ _ _
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq
  · intro i j h' e' v w h e a d hi _ _ _ _
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq

/-- Currency of the unzeroed-allocation run: it has no access, send or grant. -/
theorem xFresh_current : Current xFresh := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c m ch r a hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c d h a shp hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- The unzeroed-allocation run leaks nothing: it ends no context. -/
theorem xFresh_noLeak : NoLeak xFresh := by
  refine noLeak_of_held ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c h shp hi _
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c l r shp hi
    refine ⟨?_, ?_⟩
    · intro a ha hai
      rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
    · intro w hw hwi
      rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c d h shp hi _
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c d l r shp hi
    refine ⟨?_, ?_⟩
    · intro a ha hai
      rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
    · intro w hw hwi
      rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c₀ c hsx l r shp hi
    refine ⟨?_, ?_⟩
    · intro a ha hai
      rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
    · intro w hw hwi
      rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Confinement of the unzeroed-allocation run: it grants nothing. -/
theorem xFresh_confined : Confined xFresh := by
  intro i c d h a shp hi
  rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Lock discipline of the unzeroed-allocation run: it acquires and releases no lock. -/
theorem xFresh_lockDiscipline : LockDiscipline xFresh := by
  constructor
  · intro i c l rank hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c l hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Answer provenance of the unzeroed-allocation run: the unzeroed allocation cites no answer. -/
theorem xFresh_askProvenance : AskProvenance xFresh := by
  intro i e a c m hi hc _
  rcases xFresh_cases i e hi with ⟨_, rfl⟩
  cases hc

/-- Constant time of the unzeroed-allocation run: it compares nothing. -/
theorem xFresh_constTime : ConstTime xFresh (some 0) := by
  intro i c a b dur fa fb told n hi _
  rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- No downward flow in the unzeroed-allocation run: it sends nothing. -/
theorem xFresh_noDownFlow : NoDownFlow xFresh (fun ch => ch) := by
  intro i c m ch r a hi
  rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Cryptographic hygiene of the unzeroed-allocation run: it accesses, encrypts, wraps and compares
    nothing. -/
theorem xFresh_cryptoHygiene : CryptoHygiene xFresh := by
  have hnw : ∀ i c key dest, xFresh.event i ≠ some (.wrap c key dest) := by
    intro i c key dest hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap hnw ?_ ?_⟩
  · intro i h e a d hi n size owner label purpose hc
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c key nonce purpose algo d nf hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c key dest hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c a b dur fa fb told hct
    rcases xFresh_cases i _ hct with ⟨_, heq⟩; cases heq
  · intro i hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

  · intro i hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Erasure of the unzeroed-allocation run: it switches no domain and ends no cell. -/
theorem xFresh_erasure : Erasure xFresh (fun _ => false) := by
  refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_, fun i h hend => ?_, fun i h hend => ?_⟩
  · rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
      rcases xFresh_cases _ _ he with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
      rcases xFresh_cases _ _ he with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Budgets of the unzeroed-allocation run: its only event takes no time. -/
theorem xFresh_budgetsMet : BudgetsMet xFresh (fun _ => some 0) := by
  intro d b hb is hnodup _ hall
  have hzero : (is.filterMap fun i => (xFresh.event i).map Ev.archDuration).sum = 0 := by
    rw [List.sum_eq_zero_iff_forall_eq_nat]
    intro x hx
    obtain ⟨i, hi, hxi⟩ := List.mem_filterMap.mp hx
    rcases (Option.map_eq_some_iff.mp hxi) with ⟨e, hev, rfl⟩
    rcases xFresh_cases i e hev with ⟨_, rfl⟩
    rfl
  rw [hzero]
  exact Nat.zero_le b

/-- The unzeroed-allocation run is consistent. -/
theorem xFresh_consistent : Consistent xFresh (fun ch => ch) (some 0) (fun _ => some 0) (fun _ => true) (fun _ => false) true :=
  ⟨xFresh_wf, xFresh_spatial, xFresh_temporal, xFresh_disjoint, xFresh_raceFree, xFresh_current, xFresh_noLeak,
    xFresh_confined, xFresh_lockDiscipline, xFresh_askProvenance, xFresh_constTime, xFresh_noDownFlow,
    xFresh_cryptoHygiene, xFresh_erasure, xFresh_budgetsMet, required_ofList _ _ rfl, crash_ofList _ _ rfl,
    exclusive_ofList _ _ rfl, readsFromReal_ofList _ _ rfl⟩

end Gabbro.Core.Axiomatic
