module

public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon
import Init.Omega
import Mathlib.Tactic.IntervalCases

/-
  Independence of guarantee 14 of machine B (`NonVacuous.GuaranteeList`): erasure. The witness
  allocates a secret cell, writes it and switches domain without erasing it; the write is spatially and
  temporally safe.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The handle used by the erasure run. -/
def hE : Handle := ⟨0, 0, true⟩

/-- The write event used by the erasure run. -/
def eWrE : Event := ⟨0, .write, 0, .na, 0, none, 1, 0, 1⟩

/-- The event list for erasure independence: secret allocation, write, free, domain switch. The free ends
    the cell before the switch (the new `NoLeak` switch clause) without erasing it, so erasure still fails. -/
def evsE : List Ev := [.alloc 0 0 1 0 0 1 .data 0 0 (fun _ => some (0, 1)) 0, .access hE eWrE none 0,
  .free 0 hE 0 0, .switchDomain 0 5]

/-- The run for erasure independence. -/
def xErase : Execution := Execution.ofList evsE (fun _ => 0)

/-- Every event of the erasure run is one of its four list entries. -/
theorem xErase_cases : ∀ i (e : Ev), xErase.event i = some e →
    (i = 0 ∧ e = .alloc 0 0 1 0 0 1 .data 0 0 (fun _ => some (0, 1)) 0) ∨
    (i = 1 ∧ e = .access hE eWrE none 0) ∨ (i = 2 ∧ e = .free 0 hE 0 0) ∨
    (i = 3 ∧ e = .switchDomain 0 5) := by
  intro i e h
  have h' : ([.alloc 0 0 1 0 0 1 .data 0 0 (fun _ => some (0, 1)) 0, .access hE eWrE none 0,
    .free 0 hE 0 0, .switchDomain 0 5] : List Ev)[i]? = some e := h
  have hlt : i < 4 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inl ⟨rfl, h'.symm⟩
  · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h'
    exact Or.inr (Or.inl ⟨rfl, h'.symm⟩)
  · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h'
    exact Or.inr (Or.inr (Or.inl ⟨rfl, h'.symm⟩))
  · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h'
    exact Or.inr (Or.inr (Or.inr ⟨rfl, h'.symm⟩))

/-- Membership in the erasure list is one of the four entries. -/
theorem xErase_mem_cases : ∀ {e : Ev}, e ∈ evsE →
    e = .alloc 0 0 1 0 0 1 .data 0 0 (fun _ => some (0, 1)) 0 ∨ e = .access hE eWrE none 0 ∨
    e = .free 0 hE 0 0 ∨ e = .switchDomain 0 5 := by
  intro e he
  simp only [evsE, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the erasure run lies in its list. -/
theorem xErase_mem_of {l : Nat} {e : Ev} (h : xErase.event l = some e) : e ∈ evsE :=
  List.mem_of_getElem? h

/-- The synchronisation of the erasure run goes forward: it has none. -/
theorem xErase_sw : ∀ i j, Sw xErase i j → i < j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj⟩ |
    ⟨c, c', hi, hj⟩ |
    ⟨_, ⟨_, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩⟩ | ⟨_, _, _, _, _, _, hi, hj, _, _, _, _⟩ |
    ⟨_, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, hi, _, _, _, _, _⟩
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
  rcases hE with ⟨c, h, d, shp, heq, hb, hg⟩ | ⟨c, h, heq, hb, hg⟩ | ⟨c, h, heq, hb, hg⟩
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
  rcases hL with ⟨d, a, _, heq⟩ | ⟨d, _, heq⟩ | heq | heq | heq | heq | heq | ⟨_, _, heq⟩ | ⟨d, heq⟩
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
  refine ⟨?_, spatialCompare_ofList _ _ rfl⟩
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
    · exact ⟨0, 1, 0, 1, .data, 0, ⟨0, 0, _, _, rfl⟩, le_rfl, (by show (0:ℕ) < 1; omega), (by omega), (by show (0 : Nat) + 1 ≤ 2 ^ 64; omega), fun _ h => by cases h⟩
  · cases heq
  · cases heq

/-- The erasure run is temporally safe. -/
theorem xErase_temporal : Temporal xErase := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i ev c h hi hu
    have hc := xErase_cases i _ hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, he⟩ | ⟨rfl, he2⟩ | ⟨rfl, rfl⟩
    · exact (hu : False).elim
    · cases he
      have hu' : h = hE ∧ (eWrE).ctx = c := hu
      obtain ⟨hHh, hctx⟩ := hu'
      subst hHh
      subst hctx
      refine ⟨?_, ?_⟩
      · exact ⟨0, Hb.po xErase_po01, Or.inl ⟨1, 0, 1, .data, 0, 0, _, _, rfl, rfl⟩,
          fun l h1 h2 => xErase_noLoses _ _ _ (by
            have a1 := xErase_hb 0 l h1
            have a2 := xErase_hb l 1 h2
            omega)⟩
      · exact ⟨0, 1, 0, 1, .data, 0, ⟨0, 0, _, _, rfl⟩, Hb.po xErase_po01, noCrashBetween_ofList rfl,
          fun f hf => by
            obtain ⟨hf2, -, -⟩ := xErase_ends f 0 0 hf
            subst hf2
            exact Or.inr (Hb.po xErase_po12)⟩
    · cases he2
      have hu' : c = 0 ∧ h = hE := hu
      obtain ⟨hctx, hHh⟩ := hu'
      subst hHh
      subst hctx
      refine ⟨?_, ?_⟩
      · exact ⟨0, (Hb.po xErase_po01).trans (Hb.po xErase_po12), Or.inl ⟨1, 0, 1, .data, 0, 0, _, _, rfl, rfl⟩,
          fun l h1 h2 => xErase_noLoses _ _ _ (by
            have a1 := xErase_hb 0 l h1
            have a2 := xErase_hb l 2 h2
            omega)⟩
      · exact ⟨0, 1, 0, 1, .data, 0, ⟨0, 0, _, _, rfl⟩,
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
    obtain ⟨c, dur, _, _, heq⟩ := hca
    obtain ⟨c', dur', _, _, heq'⟩ := hcb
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

/-- The erasure run is disjoint and race free. -/
theorem xErase_disjointRace : Disjoint xErase ∧ RaceFree xErase := by
  have hsize : ∀ a b s g o l k p, xErase.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    obtain ⟨c, dur, _, _, heq⟩ := ha
    have hc := xErase_cases a _ heq
    rcases hc with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
    · cases heq2
      exact ⟨by omega, by omega⟩
    · cases heq2
    · cases heq2
    · cases heq2
  refine ⟨?_, ?_⟩
  · refine ⟨hsize, ?_⟩
    intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    obtain ⟨c, dur, _, _, heq⟩ := ha
    obtain ⟨c', dur', _, _, heq'⟩ := hb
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
  · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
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

/-- The erasure run has no pending effects, leaks or grants. -/
theorem xErase_noEffectLeak : Current xErase ∧ NoLeak xErase ∧ Confined xErase := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
      · cases heq
      · rw [Ev.access.injEq] at heq
        cases heq.2.2.1
      · cases heq
      · cases heq
    · intro i c m ch r a hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h a shp hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h hi hh
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l r hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xErase_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        have hc := xErase_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h hi hh
      have hc := xErase_cases i _ hi
      rcases hc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
        intro _
        obtain ⟨s, -, hg, -⟩ := hh
        rcases hg with ⟨size, owner, label, kind, purpose, dur, ly, shp, hev, -⟩ |
          ⟨d', a', _, hev⟩ | ⟨d', _, hev⟩ | ⟨h0, hev, -, -, -⟩ | ⟨c', hs, hev, -, -⟩
        · rcases xErase_cases s _ hev with ⟨rfl, he2⟩ | ⟨-, he2⟩ | ⟨-, he2⟩ | ⟨-, he2⟩
          · have hb0 : h.base = 0 ∧ h.gen = 0 := by
              simp only [Ev.alloc.injEq] at he2
              exact ⟨he2.2.1, he2.2.2.2.1⟩
            exact ⟨2, Or.inl ⟨0, hE, 0, 0, rfl, hb0.1.symm, hb0.2.symm⟩, Hb.po xErase_po23⟩
          · cases he2
          · cases he2
          · cases he2
        · rcases xErase_cases s _ hev with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
        · rcases xErase_cases s _ hev with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
        · rcases xErase_cases s _ hev with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
        · rcases xErase_cases s _ hev with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d l r hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rcases xErase_cases a _ ha with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        rcases xErase_cases w _ hw with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c₀ c hsx l r hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xErase_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        have hc := xErase_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d h a shp hi
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
/-- The erasure run keeps locks, provenance, time and flows. -/
theorem xErase_controlFlow : LockDiscipline xErase ∧ AskProvenance xErase ∧ ConstTime xErase (some 0) ∧
    NoDownFlow xErase := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro i c l rank hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro _ _ i c m _ _ hi
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur _ _ _ hi
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    have hc := xErase_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The erasure run keeps hygiene and budgets. -/
theorem xErase_rest : CryptoHygiene xErase ∧ BudgetsMet xErase (fun _ => some 8) := by
  refine ⟨?_, ?_⟩
  have hnw : ∀ i c key dest, xErase.event i ≠ some (.wrap c key dest) := by
      intro i c key dest hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c a b dur fa fb hct
      constructor <;> intro n size owner label purpose hc
      · have hc := xErase_cases i _ hct
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · have hc := xErase_cases i _ hct
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact ofList_budgetsMet _ 0 8
      (by intro e he
          rcases xErase_mem_cases he with rfl | rfl | rfl | rfl <;> exact le_rfl)
      (by show (0:ℕ) ≤ 8; omega)

/-- The erasure run violates erasure: the secret cell was written after its creation and never erased. -/
theorem xErase_viol : ¬ Erasure xErase (fun _ => false) := by
  intro h
  have hno : ∀ s d', xErase.po s 3 → xErase.event s ≠ some (.switchDomain 0 d') := by
    intro s d' hs heq
    have hlt := xErase_hb _ _ (Hb.po hs)
    rcases xErase_cases s _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨hs2, _⟩
    · cases heq2
    · cases heq2
    · cases heq2
    · exact absurd hs2 (Nat.ne_of_lt hlt)
  have hnosp : ∀ s c0 d', xErase.event s = some (.spawn c0 0 d') → ¬ Hb xErase s 3 := by
    intro s c0 d' hs _
    rcases xErase_cases s _ hs with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  have hdom : xErase.DomainAt 0 3 0 := Or.inr ⟨fun s d' hpo hev => absurd hev (hno s d' hpo), Or.inr ⟨hnosp, rfl⟩⟩
  have hdom1 : xErase.DomainAt 0 1 0 :=
    Or.inr ⟨fun s d' hpo hev => (by
      have hlt := xErase_hb _ _ (Hb.po hpo)
      rcases xErase_cases s _ hev with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨hs2, _⟩
      · cases heq
      · cases heq
      · cases heq
      · omega), Or.inr ⟨fun s c0 d' hs _ => (by
      rcases xErase_cases s _ hs with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq), rfl⟩⟩
  rcases h.1 3 0 5 rfl 0 hdom 1 hE eWrE none 0 rfl rfl (by show (0 : Nat) < 1; omega) hdom1
    (by omega) with ⟨z, hzdisj⟩ | ⟨hcr, _⟩
  · rcases hzdisj with ⟨⟨c, h, hev, -⟩, -, -⟩ | ⟨hz1, h1z, hz2⟩
    · rcases xErase_cases z _ hev with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · have hz2' : z = 2 := by omega
      subst hz2'
      rcases hz1 with ⟨_, _, _, _, _, _, _, _, _, _, _, hev, -, -, -⟩ | ⟨_, hev, -⟩
      · rcases xErase_cases 2 _ hev with ⟨hidx, -⟩ | ⟨hidx, -⟩ | ⟨-, heq⟩ | ⟨hidx, -⟩
        · exact absurd hidx (by decide)
        · exact absurd hidx (by decide)
        · cases heq
        · exact absurd hidx (by decide)
      · rcases xErase_cases 2 _ hev with ⟨hidx, -⟩ | ⟨hidx, -⟩ | ⟨-, heq⟩ | ⟨hidx, -⟩
        · exact absurd hidx (by decide)
        · exact absurd hidx (by decide)
        · cases heq
        · exact absurd hidx (by decide)
  · exact noCrashBetween_ofList rfl hcr

/-- Erasure is independent: the erasure run satisfies every other guarantee. -/
theorem erasure_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 13 → (GuaranteeList xErase (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false))[j]!) ∧
    ¬ (GuaranteeList xErase (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false))[13]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj' : j < 19 := hj
    interval_cases j
    · show xErase.WellFormed; exact xErase_wf
    · show Spatial xErase; exact xErase_spatial
    · show Temporal xErase; exact xErase_temporal
    · show Disjoint xErase; exact xErase_disjointRace.1
    · show RaceFree xErase; exact xErase_disjointRace.2
    · show Current xErase; exact xErase_noEffectLeak.1
    · show NoLeak xErase; exact xErase_noEffectLeak.2.1
    · show Confined xErase; exact xErase_noEffectLeak.2.2
    · show LockDiscipline xErase; exact xErase_controlFlow.1
    · show AskProvenance xErase; exact xErase_controlFlow.2.1
    · show ConstTime xErase (some 0); exact xErase_controlFlow.2.2.1
    · show NoDownFlow xErase; exact xErase_controlFlow.2.2.2
    · show CryptoHygiene xErase; exact xErase_rest.1
    · exact (hne rfl).elim
    · show BudgetsMet xErase (fun _ => some 8); exact xErase_rest.2
    · show Required xErase; exact required_ofList _ _ rfl
    · show CrashConsistent xErase (fun _ => true); exact crash_ofList _ _ rfl
    · show LockExclusive xErase; exact exclusive_ofList _ _ rfl
    · show ReadsFromReal xErase; exact readsFromReal_ofList _ _ rfl
  · show ¬ Erasure xErase (fun _ => false); exact xErase_viol
  · refine ⟨?_, ?_, ?_, ?_, (CryptoHygiene.wrapClauses_of_noWrap hnw).1, (CryptoHygiene.wrapClauses_of_noWrap hnw).2.1, ⟨(CryptoHygiene.wrapClauses_of_noWrap hnw).2.2, ?_⟩⟩
    · intro i h e a d hi n size owner label purpose hc
      obtain ⟨c, dur, _, _, heq⟩ := hc
      have hcases := xErase_cases n _ heq
      rcases hcases with ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
      · simp only [Ev.alloc.injEq, reduceCtorEq, false_and, and_false] at heq2
      · cases heq2
      · cases heq2
      · cases heq2
    · intro i c key nonce purpose algo d nf hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c a b dur fa fb hct
      constructor <;> intro n size owner label purpose hc
      · have hc := xErase_cases i _ hct
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · have hc := xErase_cases i _ hct
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest hi
      have hc := xErase_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact ofList_budgetsMet _ 0 8
      (by intro e he
          rcases xErase_mem_cases he with rfl | rfl | rfl | rfl <;> exact le_rfl)
      (by show (0:ℕ) ≤ 8; omega)

/-- The erasure run violates erasure: the secret cell was written after its creation and never erased. -/
theorem xErase_viol : ¬ Erasure xErase (fun _ => false) := by
  intro h
  have hno : ∀ s d', xErase.po s 3 → xErase.event s ≠ some (.switchDomain 0 d') := by
    intro s d' hs heq
    have hlt := xErase_hb _ _ (Hb.po hs)
    rcases xErase_cases s _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨hs2, _⟩
    · cases heq2
    · cases heq2
    · cases heq2
    · exact absurd hs2 (Nat.ne_of_lt hlt)
  have hnosp : ∀ s c0 d', xErase.event s = some (.spawn c0 0 d') → ¬ Hb xErase s 3 := by
    intro s c0 d' hs _
    rcases xErase_cases s _ hs with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  have hdom : xErase.DomainAt 0 3 0 := Or.inr ⟨fun s d' hpo hev => absurd hev (hno s d' hpo), Or.inr ⟨hnosp, rfl⟩⟩
  have hdom1 : xErase.DomainAt 0 1 0 :=
    Or.inr ⟨fun s d' hpo hev => (by
      have hlt := xErase_hb _ _ (Hb.po hpo)
      rcases xErase_cases s _ hev with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨hs2, _⟩
      · cases heq
      · cases heq
      · cases heq
      · omega), Or.inr ⟨fun s c0 d' hs _ => (by
      rcases xErase_cases s _ hs with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq), rfl⟩⟩
  rcases h.1 3 0 5 rfl 0 hdom 1 hE eWrE none 0 rfl rfl (by show (0 : Nat) < 1; omega) hdom1
    (by omega) with ⟨z, hzdisj⟩ | ⟨hcr, _⟩
  · rcases hzdisj with ⟨⟨c, h, hev, -⟩, -, -⟩ | ⟨hz1, h1z, hz2⟩
    · rcases xErase_cases z _ hev with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · have hz2' : z = 2 := by omega
      subst hz2'
      rcases hz1 with ⟨_, _, _, _, _, _, _, _, _, _, _, hev, -, -, -⟩ | ⟨_, hev, -⟩
      · rcases xErase_cases 2 _ hev with ⟨hidx, -⟩ | ⟨hidx, -⟩ | ⟨-, heq⟩ | ⟨hidx, -⟩
        · exact absurd hidx (by decide)
        · exact absurd hidx (by decide)
        · cases heq
        · exact absurd hidx (by decide)
      · rcases xErase_cases 2 _ hev with ⟨hidx, -⟩ | ⟨hidx, -⟩ | ⟨-, heq⟩ | ⟨hidx, -⟩
        · exact absurd hidx (by decide)
        · exact absurd hidx (by decide)
        · cases heq
        · exact absurd hidx (by decide)
  · exact noCrashBetween_ofList rfl hcr

/-- Erasure is independent: the erasure run satisfies every other guarantee. -/
theorem erasure_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 13 → (GuaranteeList xErase (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false))[j]!) ∧
    ¬ (GuaranteeList xErase (some 0) (fun _ => some 8) (fun _ => true) (fun _ => false))[13]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj' : j < 19 := hj
    interval_cases j
    · show xErase.WellFormed; exact xErase_wf
    · show Spatial xErase; exact xErase_spatial
    · show Temporal xErase; exact xErase_temporal
    · show Disjoint xErase; exact xErase_disjointRace.1
    · show RaceFree xErase; exact xErase_disjointRace.2
    · show Current xErase; exact xErase_noEffectLeak.1
    · show NoLeak xErase; exact xErase_noEffectLeak.2.1
    · show Confined xErase; exact xErase_noEffectLeak.2.2
    · show LockDiscipline xErase; exact xErase_controlFlow.1
    · show AskProvenance xErase; exact xErase_controlFlow.2.1
    · show ConstTime xErase (some 0); exact xErase_controlFlow.2.2.1
    · show NoDownFlow xErase; exact xErase_controlFlow.2.2.2
    · show CryptoHygiene xErase; exact xErase_rest.1
    · exact (hne rfl).elim
    · show BudgetsMet xErase (fun _ => some 8); exact xErase_rest.2
    · show Required xErase; exact required_ofList _ _ rfl
    · show CrashConsistent xErase (fun _ => true); exact crash_ofList _ _ rfl
    · show LockExclusive xErase; exact exclusive_ofList _ _ rfl
    · show ReadsFromReal xErase; exact readsFromReal_ofList _ _ rfl
  · show ¬ Erasure xErase (fun _ => false); exact xErase_viol

theorem erasure_independent : ∃ x d budget recover outside,
    (∀ j, j < guaranteeCount → j ≠ 13 → (GuaranteeList x d budget recover outside)[j]!) ∧
    ¬ (GuaranteeList x d budget recover outside)[13]! :=
  ⟨xErase, some 0, fun _ => some 8, fun _ => true, fun _ => false, erasure_independent_core⟩

end Gabbro.Core.Axiomatic
