module

public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon
public import Core.Trusted.Proofs.Axiomatic.Extra.Defs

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
    [Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => none) 0,
     Ev.endCtx 0 0]
    (fun _ => 0)

/-- Every event of the run is the allocation or the end of the context. -/
theorem runNoLeak_event : ∀ i v, runNoLeak.event i = some v →
    (i = 0 ∧ v = Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => none) 0) ∨
    (i = 1 ∧ v = Ev.endCtx 0 0) := by
  intro i v h
  have he : (([Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => none) 0,
    Ev.endCtx 0 0] : List Ev)[i]? = some v) := h
  have hlen : i < 2 := (List.getElem_of_getElem? he).1
  by_cases h0 : i = 0
  · subst h0
    have e0 : runNoLeak.event 0 =
        some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => none) 0) := rfl
    rw [e0] at h
    cases h
    exact Or.inl (And.intro rfl rfl)
  · by_cases h1 : i = 1
    · subst h1
      have e1 : runNoLeak.event 1 = some (Ev.endCtx 0 0) := rfl
      rw [e1] at h
      cases h
      exact Or.inr (And.intro rfl rfl)
    · exfalso
      omega

/-- No cell ever ends in the run. -/
theorem runNoLeak_noEnds : ∀ f base gen, ¬ runNoLeak.Ends f base gen := by
  intro f base gen hends
  rcases hends with ⟨c, h, d, shp, hev, _, _⟩ | ⟨c, h, shp, hev, _, _⟩ | ⟨c, h, shp, hev, _, _⟩
  · rcases runNoLeak_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases runNoLeak_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases runNoLeak_event f _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

/-- The only created cell of the run is the allocation at index zero. -/
theorem runNoLeak_allocAt : ∀ a base size gen owner label kind purpose,
    runNoLeak.Created a base size gen owner label kind purpose →
    a = 0 ∧ base = 0 ∧ gen = 0 := by
  intro a base size gen owner label kind purpose hcr
  rcases hcr with ⟨c, dur, _, _, hev⟩ | ⟨c, dur, _, _, _, hev⟩ <;>
    rcases runNoLeak_event a _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
  · cases heq
    exact ⟨rfl, rfl, rfl⟩
  · cases heq
  · cases heq
  · cases heq

/-- Synchronisation of the run goes forward. -/
theorem runNoLeak_sw : ∀ i j, Sw runNoLeak i j → i < j := by
  intro i j h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw, hr1, ha1, hrf⟩ := h
    rcases runNoLeak_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · obtain ⟨hlt, _⟩ := h
    exact hlt
  · obtain ⟨c, c', d, e, _, hi, hj, _⟩ := h
    rcases runNoLeak_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · obtain ⟨c, c', _shp, hi, hj, _⟩ := h
    rcases runNoLeak_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
      rcases runNoLeak_event j _ hj with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩
      · cases heq2
      · cases heq2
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
    rcases runNoLeak_event i _ hp.1 with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · obtain ⟨_, _, _, _, _, hpdr⟩ := h
    exact hpdr.2.2.2.1
  · obtain ⟨_, _, _, _, _, _, _, _, hij, _⟩ := h
    exact hij
theorem runNoLeak_wf : runNoLeak.WellFormed := by
  have w := ofList_wf
    [Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => none) 0,
     Ev.endCtx 0 0]
    (fun _ => 0) runNoLeak_sw
  exact w

/-- Happens-before of the run goes forward in the index. -/
theorem runNoLeak_fwd : ∀ i j, Hb runNoLeak i j → i < j := by
  intro i j h
  exact hb_forward_of (fun a b (hh : runNoLeak.po a b) => hh.1) runNoLeak_sw h

theorem runNoLeak_hb01 : Hb runNoLeak 0 1 := by
  have hpo : runNoLeak.po 0 1 := ofList_po_mk _ _ _ _ _ _ (by omega) rfl rfl rfl rfl rfl
  exact Hb.po hpo

theorem runNoLeak_spatial : Spatial runNoLeak := by
  refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ rfl⟩
  intro i h e a d hacc
  rcases runNoLeak_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e hacc
    rcases runNoLeak_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_temporal : Temporal runNoLeak := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro i ev c h hev huses
    rcases runNoLeak_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
      cases huses
    · cases heq
      cases huses
  · intro i c key dest hev
    rcases runNoLeak_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases runNoLeak_event i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf hg
    exact False.elim (runNoLeak_noEnds f base gen hf)
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb
    obtain ⟨rfl, _, _⟩ := runNoLeak_allocAt a base size1 gen o1 l1 k1 p1 ha
    obtain ⟨rfl, _, _⟩ := runNoLeak_allocAt b base size2 gen o2 l2 k2 p2 hb
    rfl
  · intro i l w h e hi _
    rcases runNoLeak_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i l hi
    rcases runNoLeak_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v hi
    rcases runNoLeak_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v w hi _
    rcases runNoLeak_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_disjoint : Disjoint runNoLeak := by
  have hsize : ∀ a b s g o l k p, runNoLeak.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, hev⟩ | ⟨c, dur, _, _, _, hev⟩ <;>
      rcases runNoLeak_event a _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
      exact ⟨by omega, by omega⟩
    · cases heq
    · cases heq
    · cases heq
  refine ⟨hsize, ?_⟩
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne _ _
  obtain ⟨rfl, _, _⟩ := runNoLeak_allocAt a b1 s1 g1 o1 l1 k1 p1 ha
  obtain ⟨rfl, _, _⟩ := runNoLeak_allocAt b b2 s2 g2 o2 l2 k2 p2 hb
  exact absurd rfl hne

theorem runNoLeak_racefree : RaceFree runNoLeak := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj _ _ _ _
  rcases runNoLeak_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i j h e a d l w hh ee _ hdrain _ _ _
    rcases runNoLeak_event j _ hdrain with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i j l w hh ee h e a d hdrain _ _ _
    rcases runNoLeak_event i _ hdrain with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i j h e a d h' e' v w hi _ _ _ _
    rcases runNoLeak_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i j h' e' v w h e a d hi _ _ _ _
    rcases runNoLeak_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_current : Current runNoLeak := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hacc
    rcases runNoLeak_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c m ch r a hs
    rcases runNoLeak_event i _ hs with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c d h a shp hg
    rcases runNoLeak_event i _ hg with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_not_noleak : ¬ NoLeak runNoLeak := by
  intro h
  have eAlloc : runNoLeak.event 0 =
      some (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0 (fun _ => none) 0) := rfl
  have hholds : runNoLeak.Owes 0 ⟨0, 0, true⟩ 1 :=
    .made (s := 0) (Or.inl ⟨_, _, _, _, _, _, _, _, eAlloc⟩) rfl ⟨runNoLeak_hb01, by
      intro l h1l h2l
      have l1 := runNoLeak_fwd _ _ h1l
      have l2 := runNoLeak_fwd _ _ h2l
      omega⟩
  have hend : runNoLeak.event 1 = some (Ev.endCtx 0 0) := rfl
  have hleak := (h.1 1 0 ⟨0, 0, true⟩ 0 hend hholds).2 ⟨fun n c' _ _ _ _ _ _ _ _ hn => by
    rcases hn with hn | ⟨content, hn⟩ <;>
      rcases runNoLeak_event n _ hn with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq <;> exact Or.inl rfl, by
    rintro ⟨_, _, _, _, _, _, hd, _⟩
    change none = some _ at hd
    cases hd⟩
  obtain ⟨f, hends, _⟩ := hleak
  exact runNoLeak_noEnds f 0 0 hends

theorem runNoLeak_confined : Confined runNoLeak := by
  intro i c d h a shp hgr
  rcases runNoLeak_event i _ hgr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_lockdiscipline : LockDiscipline runNoLeak := by
  refine ⟨?_, ?_⟩
  · intro i c l rank hacq
    rcases runNoLeak_event i _ hacq with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c l hrel
    rcases runNoLeak_event i _ hrel with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_askprovenance : AskProvenance runNoLeak := by
  intro _ _ i c m _ _ hrecv
  rcases runNoLeak_event i _ hrecv with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_consttime : ConstTime runNoLeak (some 0) := by
  intro i c a b dur fa fb told n hct hn
  cases hn
  rcases runNoLeak_event i _ hct with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_nodownflow : NoDownFlow runNoLeak (fun ch => ch) := by
  intro i c m ch r a hs
  rcases runNoLeak_event i _ hs with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_cryptohygiene : CryptoHygiene runNoLeak := by
  refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩
  · intro i h e a d hacc n size owner label purpose hcr
    rcases runNoLeak_event i _ hacc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nonce purpose algo d nf hcr
    rcases runNoLeak_event i _ hcr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key dest hwr
    rcases runNoLeak_event i _ hwr with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c a b dur fa fb told hct
    constructor <;> intro n size owner label purpose hc
    · rcases runNoLeak_event i _ hct with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
    · rcases runNoLeak_event i _ hct with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key dest hi
    rcases runNoLeak_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

  · intro i hi
    rcases runNoLeak_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

  · intro i hi
    rcases runNoLeak_event i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_erasure : Erasure runNoLeak (fun _ => false) := by
  refine ⟨fun i c d' shp hsw => ?_, fun i c d' shp hsw => ?_, fun i h hend => ?_, fun i h hend => ?_⟩
  · rcases runNoLeak_event i _ hsw with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases runNoLeak_event i _ hsw with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
    rcases runNoLeak_event i _ he with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
    rcases runNoLeak_event i _ he with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

theorem runNoLeak_budgetsmet : BudgetsMet runNoLeak (fun _ => none) := by
  intro d b hb
  change (none : Option Nat) = some b at hb
  cases hb

/-- No-leak is independent: some run breaks it and satisfies all other guarantees. -/
theorem noleak_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 6 → (GuaranteeList runNoLeak (fun ch => ch) (some 0) (fun _ => none) (fun _ => true) (fun _ => false) true)[j]!) ∧
    ¬ (GuaranteeList runNoLeak (fun ch => ch) (some 0) (fun _ => none) (fun _ => true) (fun _ => false) true)[6]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj22 : j < 19 := hj
    have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · show LockDiscipline runNoLeak
      exact runNoLeak_lockdiscipline
    · show AskProvenance runNoLeak
      exact runNoLeak_askprovenance
    · show ConstTime runNoLeak (some 0)
      exact runNoLeak_consttime
    · show NoDownFlow runNoLeak (fun ch => ch)
      exact runNoLeak_nodownflow
    · show CryptoHygiene runNoLeak
      exact runNoLeak_cryptohygiene
    · show Erasure runNoLeak (fun _ => false)
      exact runNoLeak_erasure
    · show BudgetsMet runNoLeak (fun _ => none)
      exact runNoLeak_budgetsmet
    · show Required runNoLeak
      exact required_ofList _ _ rfl
    · show CrashConsistent runNoLeak (fun _ => true) true
      exact crash_ofList _ _ rfl
    · show LockExclusive runNoLeak
      exact exclusive_ofList _ _ rfl
    · show ReadsFromReal runNoLeak; exact readsFromReal_ofList _ _ rfl
  · show ¬ NoLeak runNoLeak
    exact runNoLeak_not_noleak

theorem noleak_independent :
    ∃ (x : Execution) (d : Option Nat) (budget : Nat → Option Nat) (recover : (Nat → Nat) → Bool)
      (outside : Gabbro.Core.Ref.Ctx → Bool),
      (∀ j, j < guaranteeCount → j ≠ 6 → (GuaranteeList x (fun ch => ch) d budget recover outside true)[j]!) ∧
      ¬ (GuaranteeList x (fun ch => ch) d budget recover outside true)[6]! :=
  ⟨runNoLeak, some 0, fun _ => none, fun _ => true, fun _ => false, noleak_independent_core⟩

end Gabbro.Core.Axiomatic
