module

public import Core.Trusted.Proofs.Axiomatic.IndepACommon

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
    [Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0,
     Ev.ask 0 0,
     Ev.recv 0 ⟨0, 0, 0⟩,
     Ev.recv 0 ⟨0, 9, 0⟩,
     Ev.access ⟨0, 0, true, 0⟩ ⟨0, .read, 5, .na, 0, none⟩ (some 2) 0]
    (fun _ => 0) (fun _ => [])

/-- Every event of the run is one of the five listed events. -/
theorem runCurrent_event : ∀ i v, runCurrent.event i = some v →
    (i = 0 ∧ v = Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) ∨
    (i = 1 ∧ v = Ev.ask 0 0) ∨
    (i = 2 ∧ v = Ev.recv 0 ⟨0, 0, 0⟩) ∨
    (i = 3 ∧ v = Ev.recv 0 ⟨0, 9, 0⟩) ∨
    (i = 4 ∧ v = Ev.access ⟨0, 0, true, 0⟩ ⟨0, .read, 5, .na, 0, none⟩ (some 2) 0) := by
  intro i v h
  have he : (([Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0,
    Ev.ask 0 0,
    Ev.recv 0 ⟨0, 0, 0⟩,
    Ev.recv 0 ⟨0, 9, 0⟩,
    Ev.access ⟨0, 0, true, 0⟩ ⟨0, .read, 5, .na, 0, none⟩ (some 2) 0] : List Ev)[i]? =
    some v) := h
  have hlen : i < 5 := (List.getElem_of_getElem? he).1
  by_cases h0 : i = 0
  · subst h0
    have e0 : runCurrent.event 0 =
        some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) := rfl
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
                some (Ev.access ⟨0, 0, true, 0⟩ ⟨0, .read, 5, .na, 0, none⟩ (some 2) 0) := rfl
            rw [e4] at h
            cases h
            exact Or.inr (Or.inr (Or.inr (Or.inr (And.intro rfl rfl))))
          · exfalso
            omega

/-- No cell ever ends in the run. -/
theorem runCurrent_noEnds : ∀ f base gen, ¬ runCurrent.Ends f base gen := by
  intro f base gen hends
  rcases hends with ⟨c, h, d, hev, _, _⟩ | ⟨c, h, hev, _, _⟩ | ⟨c, h, hev, _, _⟩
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
  obtain ⟨c, dur, hev⟩ := hcr
  rcases runCurrent_event a _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · cases heq
    exact ⟨rfl, rfl, rfl⟩
  · cases heq
  · cases heq
  · cases heq
  · cases heq

/-- Synchronisation of the run goes forward. -/
theorem runCurrent_sw : ∀ i j, Sw runCurrent i j → i < j := by
  intro i j h
  rcases h with h | h | h | h | h
  · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw, hr1, ha1, hrf⟩ := h
    rcases runCurrent_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
      cases hw
  · obtain ⟨hlt, _⟩ := h
    exact hlt
  · obtain ⟨c, c', d, e, hi, hj, _⟩ := h
    rcases runCurrent_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · obtain ⟨c, c', hi, hj⟩ := h
    rcases runCurrent_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · obtain ⟨c, c', m, q, hi, hj, _⟩ := h
    rcases runCurrent_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
      rcases runCurrent_event j _ hj with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ |
        ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩
      · cases heq2
      · cases heq2
      · cases heq2
        decide
      · cases heq2
        decide
      · cases heq2
    · cases heq
    · cases heq
    · cases heq

theorem runCurrent_wf : runCurrent.WellFormed := by
  have w := ofList_wf
    [Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0,
     Ev.ask 0 0,
     Ev.recv 0 ⟨0, 0, 0⟩,
     Ev.recv 0 ⟨0, 9, 0⟩,
     Ev.access ⟨0, 0, true, 0⟩ ⟨0, .read, 5, .na, 0, none⟩ (some 2) 0]
    (fun _ => 0) (fun _ => []) runCurrent_sw
  exact w

/-- Happens-before of the run goes forward in the index. -/
theorem runCurrent_fwd : ∀ i j, Hb runCurrent i j → i < j := by
  intro i j h
  exact hb_forward_of (fun a b (hh : runCurrent.po a b) => hh.1) runCurrent_sw h

theorem runCurrent_hb12 : Hb runCurrent 1 2 := by
  have hpo : runCurrent.po 1 2 := ofList_po_mk _ _ _ _ _ _ _ (by omega) rfl rfl rfl
  exact Hb.po hpo

theorem runCurrent_hb13 : Hb runCurrent 1 3 := by
  have hpo : runCurrent.po 1 3 := ofList_po_mk _ _ _ _ _ _ _ (by omega) rfl rfl rfl
  exact Hb.po hpo

theorem runCurrent_hb23 : Hb runCurrent 2 3 := by
  have hpo : runCurrent.po 2 3 := ofList_po_mk _ _ _ _ _ _ _ (by omega) rfl rfl rfl
  exact Hb.po hpo

theorem runCurrent_hb34 : Hb runCurrent 3 4 := by
  have hpo : runCurrent.po 3 4 := ofList_po_mk _ _ _ _ _ _ _ (by omega) rfl rfl rfl
  exact Hb.po hpo

theorem runCurrent_hb04 : Hb runCurrent 0 4 := by
  have hpo : runCurrent.po 0 4 := ofList_po_mk _ _ _ _ _ _ _ (by omega) rfl rfl rfl
  exact Hb.po hpo

theorem runCurrent_spatial : Spatial runCurrent := by
  intro i h e a d hacc
  rcases runCurrent_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · cases heq
    refine ⟨?_, ?_⟩
    · intro hw
      cases hw
    · refine ⟨0, 10, 0, 0, CellKind.data, 0, ?_, ?_⟩
      · exact ⟨0, 0, rfl⟩
      · exact ⟨by omega, by omega⟩

theorem runCurrent_temporal : Temporal runCurrent := by
  refine ⟨?_, ?_, ?_⟩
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
      refine ⟨?_, ?_⟩
      · have eAlloc : runCurrent.event 0 =
            some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) := rfl
        have hg : Execution.Gives runCurrent 0 ⟨0, 0, true, 0⟩ 0 :=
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
        · rcases hlos with ⟨d, a, hev1⟩ | ⟨d, hev1⟩ | hev1 | hev1 | hev1 |
            ⟨r, hev1⟩ | hev1
          · rw [e1eq] at hev1
            cases hev1
          · rw [e1eq] at hev1
            cases hev1
          · rw [e1eq] at hev1
            cases hev1
          · rw [e1eq] at hev1
            cases hev1
          · rw [e1eq] at hev1
            cases hev1
          · rw [e1eq] at hev1
            cases hev1
          · rw [e1eq] at hev1
            cases hev1
        · rcases hlos with ⟨d, a, hev2⟩ | ⟨d, hev2⟩ | hev2 | hev2 | hev2 |
            ⟨r, hev2⟩ | hev2
          · rw [e2eq] at hev2
            cases hev2
          · rw [e2eq] at hev2
            cases hev2
          · rw [e2eq] at hev2
            cases hev2
          · rw [e2eq] at hev2
            cases hev2
          · rw [e2eq] at hev2
            cases hev2
          · rw [e2eq] at hev2
            cases hev2
          · rw [e2eq] at hev2
            cases hev2
        · rcases hlos with ⟨d, a, hev3⟩ | ⟨d, hev3⟩ | hev3 | hev3 | hev3 |
            ⟨r, hev3⟩ | hev3
          · rw [e3eq] at hev3
            cases hev3
          · rw [e3eq] at hev3
            cases hev3
          · rw [e3eq] at hev3
            cases hev3
          · rw [e3eq] at hev3
            cases hev3
          · rw [e3eq] at hev3
            cases hev3
          · rw [e3eq] at hev3
            cases hev3
          · rw [e3eq] at hev3
            cases hev3
      · have eAlloc : runCurrent.event 0 =
            some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) := rfl
        have hc : Execution.Created runCurrent 0 0 10 0 0 0 CellKind.data 0 :=
          created_of eAlloc
        refine ⟨0, 10, 0, 0, CellKind.data, 0, hc, runCurrent_hb04, ?_⟩
        intro f hf
        exact False.elim (runCurrent_noEnds f 0 0 hf)
  · intro f g base gen hf hg
    exact False.elim (runCurrent_noEnds f base gen hf)
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb
    obtain ⟨rfl, _, _⟩ := runCurrent_allocAt a base size1 gen o1 l1 k1 p1 ha
    obtain ⟨rfl, _, _⟩ := runCurrent_allocAt b base size2 gen o2 l2 k2 p2 hb
    rfl
theorem runCurrent_disjoint : Disjoint runCurrent := by
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne _ _
  obtain ⟨rfl, _, _⟩ := runCurrent_allocAt a b1 s1 g1 o1 l1 k1 p1 ha
  obtain ⟨rfl, _, _⟩ := runCurrent_allocAt b b2 s2 g2 o2 l2 k2 p2 hb
  exact absurd rfl hne

theorem runCurrent_not_current : ¬ Current runCurrent := by
  intro h
  obtain ⟨hc1, _, _⟩ := h
  have hacc : runCurrent.event 4 =
      some (Ev.access ⟨0, 0, true, 0⟩ ⟨0, .read, 5, .na, 0, none⟩ (some 2) 0) := rfl
  have hcur := hc1 4 ⟨0, 0, true, 0⟩ ⟨0, .read, 5, .na, 0, none⟩ 2 0 hacc
  obtain ⟨c, m, hrecv, hba, hnone⟩ := hcur
  have e2eq : runCurrent.event 2 = some (Ev.recv 0 ⟨0, 0, 0⟩) := rfl
  rw [e2eq] at hrecv
  cases hrecv
  have e3eq : runCurrent.event 3 = some (Ev.recv 0 ⟨0, 9, 0⟩) := rfl
  have hbad := hnone 3 0 ⟨0, 9, 0⟩ e3eq rfl (by omega) ⟨runCurrent_hb23, runCurrent_hb34⟩
  exact hbad

theorem runCurrent_racefree : RaceFree runCurrent := by
  intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hne _ _ _
  rcases runCurrent_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · cases heq
    rcases runCurrent_event j _ hj with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ |
      ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩
    · cases heq2
    · cases heq2
    · cases heq2
    · cases heq2
    · cases heq2
      exact False.elim (hne rfl)

theorem runCurrent_noleak : NoLeak runCurrent := by
  intro i c h hev hholds
  rcases runCurrent_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_confined : Confined runCurrent := by
  intro i c d h a hgr
  rcases runCurrent_event i _ hgr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_rightsshrink : RightsShrink runCurrent := by
  intro i c h r hpr
  rcases runCurrent_event i _ hpr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_lockdiscipline : LockDiscipline runCurrent := by
  refine ⟨?_, ?_⟩
  · intro i c l rank hacq
    rcases runCurrent_event i _ hacq with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c l hrel
    rcases runCurrent_event i _ hrel with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_askprovenance : AskProvenance runCurrent := by
  intro i c m hrecv
  rcases runCurrent_event i _ hrecv with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · cases heq
  · cases heq
  · cases heq
    exact ⟨1, 0, rfl, runCurrent_hb12⟩
  · cases heq
    exact ⟨1, 0, rfl, runCurrent_hb13⟩
  · cases heq

theorem runCurrent_devicephase : DevicePhase runCurrent := by
  intro i c dev phase hdev
  rcases runCurrent_event i _ hdev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_activeonly : ActiveOnly runCurrent := by
  intro i e hev hin
  obtain ⟨s, hpo, hshape, _⟩ := hin
  rcases hshape with h | ⟨k, h⟩
  · have hcl : (s = 0 ∧ (Ev.suspend e.ctx) = Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) ∨ (s = 1 ∧ (Ev.suspend e.ctx) = Ev.ask 0 0) ∨ (s = 2 ∧ (Ev.suspend e.ctx) = Ev.recv 0 ⟨0, 0, 0⟩) ∨ (s = 3 ∧ (Ev.suspend e.ctx) = Ev.recv 0 ⟨0, 9, 0⟩) ∨ (s = 4 ∧ (Ev.suspend e.ctx) = Ev.access ⟨0, 0, true, 0⟩ ⟨0, .read, 5, .na, 0, none⟩ (some 2) 0) := (runCurrent_event s (Ev.suspend e.ctx) h)
    rcases hcl with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · exact Ev.noConfusion heq
    · exact Ev.noConfusion heq
    · exact Ev.noConfusion heq
    · exact Ev.noConfusion heq
    · exact Ev.noConfusion heq
  · have hcl : (s = 0 ∧ (Ev.stopCore e.ctx k) = Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) ∨ (s = 1 ∧ (Ev.stopCore e.ctx k) = Ev.ask 0 0) ∨ (s = 2 ∧ (Ev.stopCore e.ctx k) = Ev.recv 0 ⟨0, 0, 0⟩) ∨ (s = 3 ∧ (Ev.stopCore e.ctx k) = Ev.recv 0 ⟨0, 9, 0⟩) ∨ (s = 4 ∧ (Ev.stopCore e.ctx k) = Ev.access ⟨0, 0, true, 0⟩ ⟨0, .read, 5, .na, 0, none⟩ (some 2) 0) := (runCurrent_event s (Ev.stopCore e.ctx k) h)
    rcases hcl with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · exact Ev.noConfusion heq
    · exact Ev.noConfusion heq
    · exact Ev.noConfusion heq
    · exact Ev.noConfusion heq
    · exact Ev.noConfusion heq
theorem runCurrent_crashconsistent : CrashConsistent runCurrent := by
  intro i hc
  rcases runCurrent_event i _ hc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_consttime : ConstTime runCurrent 0 := by
  intro i c a b dur hct
  rcases runCurrent_event i _ hct with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_barriercomplete : BarrierComplete runCurrent := by
  intro i c g hbar
  rcases runCurrent_event i _ hbar with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_jumpdeclared : JumpDeclared runCurrent := by
  intro i c s hj
  rcases runCurrent_event i _ hj with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_nodownflow : NoDownFlow runCurrent := by
  intro i c m ch r a hs
  rcases runCurrent_event i _ hs with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_cryptohygiene : CryptoHygiene runCurrent := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hacc n size owner label purpose hcr
    rcases runCurrent_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq
    · cases heq
      have ha0 := runCurrent_allocAt n 0 size 0 owner label CellKind.key purpose hcr
      obtain ⟨c, dur, hev⟩ := hcr
      obtain ⟨rfl, hb0, hg0⟩ := ha0
      have eA0 : runCurrent.event 0 =
          some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0) := rfl
      rw [eA0] at hev
      cases hev
  · intro i c key nonce purpose algo d hcr
    rcases runCurrent_event i _ hcr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key dest hwr
    rcases runCurrent_event i _ hwr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
      ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_erasure : Erasure runCurrent := by
  intro i c d' hsw hdom n base size gen label kind purpose hcr hlab hhb
  rcases runCurrent_event i _ hsw with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_takebackorder : TakeBackOrder runCurrent := by
  intro i c h htb n size owner label kind purpose hcr hlab
  rcases runCurrent_event i _ htb with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
    ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runCurrent_budgetsmet : BudgetsMet runCurrent (fun _ => none) := by
  intro d b hb
  change (none : Option Nat) = some b at hb
  cases hb

/-- Currency is independent: some run breaks it and satisfies all other guarantees. -/
theorem current_independent :
    ∃ (x : Execution) (d : Nat) (budget : Nat → Option Nat),
      (∀ j, j < guaranteeCount → j ≠ 5 → (GuaranteeList x d budget)[j]!) ∧
      ¬ (GuaranteeList x d budget)[5]! := by
  refine ⟨runCurrent, 0, fun _ => none, ?_, ?_⟩
  · intro j hj hne
    have hj22 : j < 22 := hj
    have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨
        j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨
        j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show runCurrent.WellFormed
      exact runCurrent_wf
    · show Spatial runCurrent
      exact runCurrent_spatial
    · show Temporal runCurrent
      exact runCurrent_temporal
    · show Disjoint runCurrent
      exact runCurrent_disjoint
    · show RaceFree runCurrent
      exact runCurrent_racefree
    · show NoLeak runCurrent
      exact runCurrent_noleak
    · show Confined runCurrent
      exact runCurrent_confined
    · show RightsShrink runCurrent
      exact runCurrent_rightsshrink
    · show LockDiscipline runCurrent
      exact runCurrent_lockdiscipline
    · show AskProvenance runCurrent
      exact runCurrent_askprovenance
    · show DevicePhase runCurrent
      exact runCurrent_devicephase
    · show ActiveOnly runCurrent
      exact runCurrent_activeonly
    · show CrashConsistent runCurrent
      exact runCurrent_crashconsistent
    · show ConstTime runCurrent 0
      exact runCurrent_consttime
    · show BarrierComplete runCurrent
      exact runCurrent_barriercomplete
    · show JumpDeclared runCurrent
      exact runCurrent_jumpdeclared
    · show NoDownFlow runCurrent
      exact runCurrent_nodownflow
    · show CryptoHygiene runCurrent
      exact runCurrent_cryptohygiene
    · show Erasure runCurrent
      exact runCurrent_erasure
    · show TakeBackOrder runCurrent
      exact runCurrent_takebackorder
    · show BudgetsMet runCurrent (fun _ => none)
      exact runCurrent_budgetsmet
  · show ¬ Current runCurrent
    exact runCurrent_not_current

end Gabbro.Core.Axiomatic
