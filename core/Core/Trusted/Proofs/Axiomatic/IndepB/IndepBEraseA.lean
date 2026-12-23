module

public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBEraseBase
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon
import Init.Omega
import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.Axiomatic.Extra.Defs

/-
  First part, split out of `IndepB/IndepBErase` for size.
  Independence of guarantee 14 of machine B (`NonVacuous.GuaranteeList`): erasure. The witness
  allocates a secret cell, writes it and switches domain without erasing it; the write is spatially and
  temporally safe.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The synchronisation of the erasure run goes forward: it has none. -/
theorem xErase_sw : ∀ i j, Sw xErase i j → i < j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj⟩ |
    ⟨c, c', _shp, hi, hj⟩ |
    ⟨_, ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩⟩ | ⟨_, _, _, _, _, _, _, hi, hj, _, _, _, _⟩ |
    ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, hp, -⟩ | ⟨_, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, hi, _, _, _⟩
  · obtain ⟨hr1, _, _⟩ := hw2
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨rfl, he⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
    · cases heq
    · cases he
      cases hr1
    · cases heq
    · cases heq
  · exact h.1
  · have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xErase_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xErase_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xErase_cases j _ hj
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xErase_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xErase_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xErase_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xErase_cases i _ hp.1
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- Happens-before of the erasure run goes forward. -/
theorem xErase_hb : ∀ a b, Hb xErase a b → a < b := fun _ _ h =>
  hb_forward_of (ofList_po_forward _ _) xErase_sw h

/-- The erasure run is well formed. -/
theorem xErase_wf : xErase.WellFormed := ofList_wf _ _ xErase_sw

/-- Program order links allocation to the write and the write to the switch. -/
theorem xErase_po01 : xErase.po 0 1 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- Program order links the write to the free. -/
theorem xErase_po12 : xErase.po 1 2 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- Program order links the free to the switch. -/
theorem xErase_po23 : xErase.po 2 3 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- The erasure run ends its one cell at the free, index `2`. -/
theorem xErase_ends : ∀ f base gen, xErase.Ends f base gen → f = 2 ∧ base = 0 ∧ gen = 0 := by
  intro f base gen hE
  simp only [Execution.Ends] at hE
  rcases hE with ⟨c, h, d, shp, heq, hb, hg, -⟩ | ⟨c, h, _, heq, hb, hg⟩ | ⟨c, h, _, heq, hb, hg⟩
  · rcases xErase_cases f _ heq with ⟨hf, he⟩ | ⟨hf, he⟩ | ⟨hf, he⟩ | ⟨hf, he⟩
    · cases he
    · cases he
    · cases he
      exact ⟨hf, hb.symm, hg.symm⟩
    · cases he
  · rcases xErase_cases f _ heq with ⟨hf, he⟩ | ⟨hf, he⟩ | ⟨hf, he⟩ | ⟨hf, he⟩ <;> cases he
  · rcases xErase_cases f _ heq with ⟨hf, he⟩ | ⟨hf, he⟩ | ⟨hf, he⟩ | ⟨hf, he⟩ <;> cases he

/-- The erasure run gives away no handle except by allocation. -/
theorem xErase_noLoses : ∀ c h l, l ≠ 2 ∧ l ≠ 3 → ¬ xErase.Loses c h l := by
  intro c h l hl2 hL
  simp only [Execution.Loses] at hL
  rcases hL with ⟨d, a, _, heq⟩ | ⟨d, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, _, heq, -, -⟩ | ⟨_, heq⟩ | heq | heq | heq |
    ⟨_, _, _, heq⟩ | ⟨d, _, heq⟩
  · rcases xErase_mem_cases (xErase_mem_of heq) with h | h | h | h <;> cases h
  · rcases xErase_cases l _ heq with ⟨h1, he⟩ | ⟨h1, he⟩ | ⟨h1, he⟩ | ⟨h1, he⟩
    · cases he
    · cases he
    · subst h1
      exact absurd rfl hl2.1
    · cases he
  · rcases xErase_mem_cases (xErase_mem_of heq) with h | h | h | h <;> cases h
  · rcases xErase_mem_cases (xErase_mem_of heq) with h | h | h | h <;> cases h
  · rcases xErase_mem_cases (xErase_mem_of heq) with h | h | h | h <;> cases h
  · rcases xErase_mem_cases (xErase_mem_of heq) with h | h | h | h <;> cases h
  · rcases xErase_mem_cases (xErase_mem_of heq) with h | h | h | h <;> cases h
  · rcases xErase_mem_cases (xErase_mem_of heq) with h | h | h | h <;> cases h
  · rcases xErase_mem_cases (xErase_mem_of heq) with h | h | h | h <;> cases h
  · rcases xErase_mem_cases (xErase_mem_of heq) with h | h | h | h <;> cases h
  · rcases xErase_cases l _ heq with ⟨h1, -⟩ | ⟨h1, he⟩ | ⟨h1, he⟩ | ⟨h1, -⟩
    · subst h1
      cases heq
    · subst h1
      cases he
    · subst h1
      cases he
    · subst h1
      exact absurd rfl hl2.2

/-- The erasure run is spatially safe. -/
theorem xErase_spatial : Spatial xErase := by
  refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ rfl⟩
  intro i h e a d hi
  have hc := xErase_cases i _ hi
  rcases hc with ⟨_, heq⟩ | ⟨rfl, he⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
  · cases heq
  · cases he
    refine ⟨?_, ?_, ?_⟩
    · intro _
      rfl
    · show (0 : Nat) < 2 ^ 64
      omega
    · exact ⟨0, 1, 0, 1, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, le_rfl, (by show (0:ℕ) < 1; omega), (by omega),
        (by show (0 : Nat) + 1 ≤ 2 ^ 64; omega), fun _ h => by cases h⟩
  · cases heq
  · cases heq
  · intro i h e hi
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The erasure run is temporally safe. -/
theorem xErase_temporal : Temporal xErase := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro i ev c h hi hu
    have hc := xErase_cases i _ hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, he⟩ | ⟨rfl, he2⟩ | ⟨rfl, rfl⟩
    · exact (hu : False).elim
    · cases he
      have hu' : h = hE ∧ (eWrE).ctx = c := hu
      obtain ⟨hHh, hctx⟩ := hu'
      subst hHh
      subst hctx
      refine Or.inl ⟨?_, ?_⟩
      · exact ⟨0, Hb.po xErase_po01, Or.inl ⟨1, 0, 1, .data, 0, 0, _, _, rfl, rfl⟩,
          fun l h1 h2 => xErase_noLoses _ _ _ (by
            have a1 := xErase_hb 0 l h1
            have a2 := xErase_hb l 1 h2
            omega)⟩
      · exact ⟨0, 1, 0, 1, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, Hb.po xErase_po01, noCrashBetween_ofList rfl,
          fun f hf => by
            obtain ⟨hf2, -, -⟩ := xErase_ends f 0 0 hf
            subst hf2
            exact Or.inr (Hb.po xErase_po12)⟩
    · cases he2
      have hu' : c = 0 ∧ h = hE := hu
      obtain ⟨hctx, hHh⟩ := hu'
      subst hHh
      subst hctx
      refine Or.inl ⟨?_, ?_⟩
      · exact ⟨0, (Hb.po xErase_po01).trans (Hb.po xErase_po12), Or.inl ⟨1, 0, 1, .data, 0, 0, _, _, rfl, rfl⟩,
          fun l h1 h2 => xErase_noLoses _ _ _ (by
            have a1 := xErase_hb 0 l h1
            have a2 := xErase_hb l 2 h2
            omega)⟩
      · exact ⟨0, 1, 0, 1, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩,
          (Hb.po xErase_po01).trans (Hb.po xErase_po12), noCrashBetween_ofList rfl,
          fun f hf => by
            obtain ⟨hf2, -, -⟩ := xErase_ends f 0 0 hf
            subst hf2
            exact Or.inl rfl⟩
    · exact (hu : False).elim
  · intro i c key dest hev
    rcases xErase_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases xErase_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf hg
    obtain ⟨hf2, -, -⟩ := xErase_ends f base gen hf
    obtain ⟨hg2, -, -⟩ := xErase_ends g base gen hg
    exact hf2.trans hg2.symm
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    rcases hca with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases hcb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩
    all_goals
      have ha0 : a = 0 := by
        have hc := xErase_cases a _ heq
        rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
        · cases heq2
        · cases heq2
      have hb0 : b = 0 := by
        have hc := xErase_cases b _ heq'
        rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
        · cases heq2
        · cases heq2
      exact ha0.trans hb0.symm

  · intro i l w h e hi _
    rcases xErase_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i l hi
    rcases xErase_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v hi
    rcases xErase_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v w hi _
    rcases xErase_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

/-- The erasure run is disjoint and race free. -/

theorem xErase_disjointRace : Disjoint xErase ∧ RaceFree xErase := by
  have hsize : ∀ a b s g o l k p, xErase.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      have hc := xErase_cases a _ heq <;> rcases hc with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
    · cases heq2
      exact ⟨by omega, by omega⟩
    · cases heq2
    · cases heq2
    · cases heq2
    · cases heq2
    · cases heq2
    · cases heq2
    · cases heq2
  refine ⟨?_, ?_⟩
  · refine ⟨hsize, ?_⟩
    intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases hb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩
    all_goals
      have ha0 : a = 0 := by
        have hc := xErase_cases a _ heq
        rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
        · cases heq2
        · cases heq2
      have hb0 : b = 0 := by
        have hc := xErase_cases b _ heq'
        rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
        · cases heq2
        · cases heq2
      exact absurd (ha0.trans hb0.symm) hne
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    have hi1 : i = 1 := by
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨h, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      · cases heq
      · exact h
      · cases heq
      · cases heq
    have hj1 : j = 1 := by
      have hc := xErase_cases j _ hj
      rcases hc with ⟨_, heq⟩ | ⟨h, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      · cases heq
      · exact h
      · cases heq
      · cases heq
    subst hi1
    subst hj1
    rw [hj] at hi
    simp only [Option.some.injEq, Ev.access.injEq] at hi
    have he12 : e2 = e1 := hi.2.1
    rw [he12] at hctx
    exact (hctx rfl).elim
    · intro i j h e a d l w hh ee _ hdrain _ _ _
      have hc := xErase_cases j _ hdrain
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j l w hh ee h e a d hdrain _ _ _
      have hc := xErase_cases i _ hdrain
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h e a d h' e' v w _ hj _ _ _
      have hc := xErase_cases j _ hj
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h' e' v w h e a d hi _ _ _ _
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

end Gabbro.Core.Axiomatic
