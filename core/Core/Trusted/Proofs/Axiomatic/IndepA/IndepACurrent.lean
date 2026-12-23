module

public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon

/-
  Currency is independent: an access authorised by a superseded answer breaks currency (a
  newer answer to the same question arrived between the authorising answer and the access)
  while every other single-run guarantee holds. All events share one context, so program
  order is the index order and happens-before is straightforward.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The run that breaks currency alone: an access on a stale answer. -/
def runCurrent : Execution :=
  Execution.ofList
    [Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => some (0, 1)) 0,
     Ev.ask 0 0,
     Ev.recv 0 ⟨0, 0, 0⟩,
     Ev.recv 0 ⟨0, 9, 0⟩,
     Ev.access ⟨0, 0, true⟩ ⟨0, .write, 5, .na, 0, none, 1, 0, 0⟩ (some 2) 0]
    (fun _ => 0)

/-- Every event of the run is one of the five listed events. -/
theorem runCurrent_event : ∀ i v, runCurrent.event i = some v →
    (i = 0 ∧ v = Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => some (0, 1)) 0) ∨
    (i = 1 ∧ v = Ev.ask 0 0) ∨
    (i = 2 ∧ v = Ev.recv 0 ⟨0, 0, 0⟩) ∨
    (i = 3 ∧ v = Ev.recv 0 ⟨0, 9, 0⟩) ∨
    (i = 4 ∧ v = Ev.access ⟨0, 0, true⟩ ⟨0, .write, 5, .na, 0, none, 1, 0, 0⟩ (some 2) 0) := by
  intro i v h
  have he : (([Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => some (0, 1)) 0,
    Ev.ask 0 0,
    Ev.recv 0 ⟨0, 0, 0⟩,
    Ev.recv 0 ⟨0, 9, 0⟩,
    Ev.access ⟨0, 0, true⟩ ⟨0, .write, 5, .na, 0, none, 1, 0, 0⟩ (some 2) 0] : List Ev)[i]? =
    some v) := h
  have hlen : i < 5 := (List.getElem_of_getElem? he).1
  by_cases h0 : i = 0
  · subst h0
    have e0 : runCurrent.event 0 =
        some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => some (0, 1)) 0) := rfl
    rw [e0] at h
    cases h
    exact Or.inl (And.intro rfl rfl)
  · by_cases h1 : i = 1
    · subst h1
      have e1 : runCurrent.event 1 = some (Ev.ask 0 0) := rfl
      rw [e1] at h
      cases h
      exact Or.inr (Or.inl (And.intro rfl rfl))
    · by_cases h2 : i = 2
      · subst h2
        have e2 : runCurrent.event 2 = some (Ev.recv 0 ⟨0, 0, 0⟩) := rfl
        rw [e2] at h
        cases h
        exact Or.inr (Or.inr (Or.inl (And.intro rfl rfl)))
      · by_cases h3 : i = 3
        · subst h3
          have e3 : runCurrent.event 3 = some (Ev.recv 0 ⟨0, 9, 0⟩) := rfl
          rw [e3] at h
          cases h
          exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro rfl rfl))))
        · by_cases h4 : i = 4
          · subst h4
            have e4 : runCurrent.event 4 =
                some (Ev.access ⟨0, 0, true⟩ ⟨0, .write, 5, .na, 0, none, 1, 0, 0⟩ (some 2) 0) := rfl
            rw [e4] at h
            cases h
            exact Or.inr (Or.inr (Or.inr (Or.inr (And.intro rfl rfl))))
          · exfalso
            omega

/-- No cell ever ends in the run. -/
theorem runCurrent_noEnds : ∀ f base gen, ¬ runCurrent.Ends f base gen := by
  intro f base gen hends
  rcases hends with ⟨c, h, d, shp, hev, _, _⟩ | ⟨c, h, shp, hev, _, _⟩ | ⟨c, h, shp, hev, _, _⟩
  · rcases runCurrent_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases runCurrent_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases runCurrent_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

/-- The only created cell of the run is the allocation at index zero. -/
theorem runCurrent_allocAt : ∀ a base size gen owner label kind purpose,
    runCurrent.Created a base size gen owner label kind purpose →
    a = 0 ∧ base = 0 ∧ gen = 0 := by
  intro a base size gen owner label kind purpose hcr
  rcases hcr with ⟨c, dur, _, _, hev⟩ | ⟨c, dur, _, _, _, hev⟩ <;>
    rcases runCurrent_event a _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  exact ⟨rfl, rfl, rfl⟩

/-- Synchronisation of the run goes forward. -/
theorem runCurrent_sw : ∀ i j, Sw runCurrent i j → i < j := by
  intro i j h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw, hr1, ha1, hrf⟩ := h
    rcases runCurrent_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
      exact hrf.2.2
  · obtain ⟨hlt, _⟩ := h
    exact hlt
  · obtain ⟨c, c', d, e, _, hi, hj, _⟩ := h
    rcases runCurrent_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · obtain ⟨c, c', _shp, hi, hj⟩ := h
    rcases runCurrent_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · exact h.1
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, hij, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ := h
    exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ := h
    exact hij
  · obtain ⟨hh, ee, ll, hp, hj⟩ := h
    rcases runCurrent_event i _ hp.1 with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · obtain ⟨_, _, _, _, _, hpdr⟩ := h
    exact hpdr.2.2.2.1
  · obtain ⟨_, _, _, _, _, _, _, _, hij, _⟩ := h
    exact hij
theorem runCurrent_wf : runCurrent.WellFormed := by
  have w := ofList_wf
    [Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => some (0, 1)) 0,
     Ev.ask 0 0,
     Ev.recv 0 ⟨0, 0, 0⟩,
     Ev.recv 0 ⟨0, 9, 0⟩,
     Ev.access ⟨0, 0, true⟩ ⟨0, .write, 5, .na, 0, none, 1, 0, 0⟩ (some 2) 0]
    (fun _ => 0) runCurrent_sw
  exact w

/-- Happens-before of the run goes forward in the index. -/
theorem runCurrent_fwd : ∀ i j, Hb runCurrent i j → i < j := by
  intro i j h
  exact hb_forward_of (fun a b (hh : runCurrent.po a b) => hh.1) runCurrent_sw h

theorem runCurrent_hb12 : Hb runCurrent 1 2 := by
  have hpo : runCurrent.po 1 2 := ofList_po_mk _ _ _ _ _ _ (by omega) rfl rfl rfl rfl rfl
  exact Hb.po hpo

theorem runCurrent_hb13 : Hb runCurrent 1 3 := by
  have hpo : runCurrent.po 1 3 := ofList_po_mk _ _ _ _ _ _ (by omega) rfl rfl rfl rfl rfl
  exact Hb.po hpo

theorem runCurrent_hb23 : Hb runCurrent 2 3 := by
  have hpo : runCurrent.po 2 3 := ofList_po_mk _ _ _ _ _ _ (by omega) rfl rfl rfl rfl rfl
  exact Hb.po hpo

theorem runCurrent_hb34 : Hb runCurrent 3 4 := by
  have hpo : runCurrent.po 3 4 := ofList_po_mk _ _ _ _ _ _ (by omega) rfl rfl rfl rfl rfl
  exact Hb.po hpo

theorem runCurrent_hb04 : Hb runCurrent 0 4 := by
  have hpo : runCurrent.po 0 4 := ofList_po_mk _ _ _ _ _ _ (by omega) rfl rfl rfl rfl rfl
  exact Hb.po hpo

theorem runCurrent_spatial : Spatial runCurrent := by
  refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ rfl⟩
  intro i h e a d hacc
  rcases runCurrent_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · cases heq
    refine ⟨?_, ?_, ?_⟩
    · intro _
      rfl
    · show (5 : Nat) < 2 ^ 64
      omega
    · refine ⟨0, 10, 0, 0, CellKind.data, 0, ?_, ?_⟩
      · exact Or.inl ⟨0, 0, _, _, rfl⟩
      · have hb1 : (0 : Nat) ≤ 5 := by omega
        have hb2 : (5 : Nat) < 0 + 10 := by omega
        exact ⟨hb1, hb2, by omega, by show (0 : Nat) + 10 ≤ 2 ^ 64; omega, fun _ h => by cases h⟩

  · intro i h e hev
    rcases runCurrent_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_temporal : Temporal runCurrent := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro i ev c h hev huses
    rcases runCurrent_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
      cases huses
    · cases heq
      cases huses
    · cases heq
      cases huses
    · cases heq
      cases huses
    · cases heq
      obtain ⟨rfl, hctx⟩ := huses
      subst hctx
      refine Or.inl ⟨?_, ?_⟩
      · have eAlloc : runCurrent.event 0 =
            some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => some (0, 1)) 0) := rfl
        have hg : Execution.Gives runCurrent 0 ⟨0, 0, true⟩ 0 :=
          gives_alloc_of eAlloc rfl
        refine ⟨0, runCurrent_hb04, hg, ?_⟩
        intro l h1l h2l
        have l1 := runCurrent_fwd _ _ h1l
        have l2 := runCurrent_fwd _ _ h2l
        have hl : l = 1 ∨ l = 2 ∨ l = 3 := by omega
        have e1eq : runCurrent.event 1 = some (Ev.ask 0 0) := rfl
        have e2eq : runCurrent.event 2 = some (Ev.recv 0 ⟨0, 0, 0⟩) := rfl
        have e3eq : runCurrent.event 3 = some (Ev.recv 0 ⟨0, 9, 0⟩) := rfl
        rcases hl with rfl | rfl | rfl <;> intro hlos
        · rcases hlos with ⟨d, a, _, hev1⟩ | ⟨d, _, hev1⟩ | ⟨_, hev1⟩ | ⟨_, hev1⟩ | ⟨_, _, hev1, -, -⟩
          | ⟨_, hev1⟩ | hev1 | hev1 | hev1 | ⟨_, _, _, hev1⟩ | ⟨d, _, hev1⟩ <;>
            (rw [e1eq] at hev1; cases hev1)
        · rcases hlos with ⟨d, a, _, hev2⟩ | ⟨d, _, hev2⟩ | ⟨_, hev2⟩ | ⟨_, hev2⟩ | ⟨_, _, hev2, -, -⟩
          | ⟨_, hev2⟩ | hev2 | hev2 | hev2 | ⟨_, _, _, hev2⟩ | ⟨d, _, hev2⟩ <;>
            (rw [e2eq] at hev2; cases hev2)
        · rcases hlos with ⟨d, a, _, hev3⟩ | ⟨d, _, hev3⟩ | ⟨_, hev3⟩ | ⟨_, hev3⟩ | ⟨_, _, hev3, -, -⟩
          | ⟨_, hev3⟩ | hev3 | hev3 | hev3 | ⟨_, _, _, hev3⟩ | ⟨d, _, hev3⟩ <;>
            (rw [e3eq] at hev3; cases hev3)
      · have eAlloc : runCurrent.event 0 =
            some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => some (0, 1)) 0) := rfl
        have hc : Execution.Created runCurrent 0 0 10 0 0 0 CellKind.data 0 :=
          created_of eAlloc
        refine ⟨0, 10, 0, 0, CellKind.data, 0, hc, runCurrent_hb04, noCrashBetween_ofList rfl, ?_⟩
        intro f hf
        exact False.elim (runCurrent_noEnds f 0 0 hf)
  · intro i c key dest hev
    rcases runCurrent_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases runCurrent_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf hg
    exact False.elim (runCurrent_noEnds f base gen hf)
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb
    obtain ⟨rfl, _, _⟩ := runCurrent_allocAt a base size1 gen o1 l1 k1 p1 ha
    obtain ⟨rfl, _, _⟩ := runCurrent_allocAt b base size2 gen o2 l2 k2 p2 hb
    rfl
  · intro i l w h e hi _
    rcases runCurrent_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i l hi
    rcases runCurrent_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v hi
    rcases runCurrent_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v w hi _
    rcases runCurrent_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_disjoint : Disjoint runCurrent := by
  refine ⟨?_, ?_⟩
  · intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, hev⟩ | ⟨c, dur, _, _, _, hev⟩ <;>
      rcases runCurrent_event a _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
        ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
    exact ⟨by omega, by omega⟩
  · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne _ _
    obtain ⟨rfl, _, _⟩ := runCurrent_allocAt a b1 s1 g1 o1 l1 k1 p1 ha
    obtain ⟨rfl, _, _⟩ := runCurrent_allocAt b b2 s2 g2 o2 l2 k2 p2 hb
    exact absurd rfl hne

theorem runCurrent_not_current : ¬ Current runCurrent := by
  intro h
  obtain ⟨hc1, _, _⟩ := h
  have hacc : runCurrent.event 4 =
      some (Ev.access ⟨0, 0, true⟩ ⟨0, .write, 5, .na, 0, none, 1, 0, 0⟩ (some 2) 0) := rfl
  have hcur := hc1 4 ⟨0, 0, true⟩ ⟨0, .write, 5, .na, 0, none, 1, 0, 0⟩ 2 0 hacc
  obtain ⟨c, m, hrecv, hba, _, hnone⟩ := hcur
  have e2eq : runCurrent.event 2 = some (Ev.recv 0 ⟨0, 0, 0⟩) := rfl
  rw [e2eq] at hrecv
  cases hrecv
  have e3eq : runCurrent.event 3 = some (Ev.recv 0 ⟨0, 9, 0⟩) := rfl
  have hbad := hnone 3 ⟨0, 9, 0⟩ e3eq rfl (by omega) ⟨runCurrent_hb23, runCurrent_hb34⟩
  exact hbad


end Gabbro.Core.Axiomatic
