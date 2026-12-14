module

public import Core.Trusted.Proofs.K3.M1.Big
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Tactic.Ring

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Allocator basis existence for one-word-row allocations of `512` words (assignment K3-W3):
  in a state whose live cells are listed, with every listed extent of positive size at most
  `512`, some `1024`-aligned slot of the first `length + 1` slots is disjoint from every live
  extent, so the premises of `Exec.alloc` for size `512` are met there. The slots are spaced
  `1024` apart; an extent of at most `512` words meets at most one of them, so with
  `length + 1` slots and `length` listed extents one slot is free.
-/

/-- A basis for an allocation of `512` words exists over a finite list of the live extents:
    aligned whenever `512 % pw = 0` forces alignment, disjoint from every live cell, freeing
    no live cell at its own base, inside the address word, and apart from the durable region
    (which is absent here). -/
theorem allocBasis_exists {s : State} {pw : Nat} {L : List (Nat × Nat)}
    (hnd : L.Nodup)
    (hL : ∀ b cell, s.cells b = some cell → cell.state ≠ .freed → (b, cell.size) ∈ L)
    (hsz : ∀ p ∈ L, 0 < p.2 ∧ p.2 ≤ 512)
    (hfit : (2 * L.length + 2) * 512 ≤ 2 ^ 64)
    (hdur : s.durRegion = none) :
    ∃ base, (512 % pw = 0 → base % pw = 0) ∧
      (∀ b cell, s.cells b = some cell → cell.state ≠ .freed →
        b + cell.size ≤ base ∨ base + 512 ≤ b) ∧
      (∀ cell, s.cells base = some cell → cell.state = .freed) ∧
      base + 512 ≤ 2 ^ 64 ∧
      (∀ b n, s.durRegion = some (b, n) →
        base + 512 ≤ b ∨ b + n ≤ base ∨ (base = b ∧ 512 = n)) := by
  by_cases hgood : ∃ j : Fin (L.length + 1), ∀ p ∈ L,
      p.1 + p.2 ≤ 1024 * j.val ∨ 1024 * j.val + 512 ≤ p.1
  · obtain ⟨j, hdisj⟩ := hgood
    have hj : j.val ≤ L.length := Nat.le_of_lt_succ j.isLt
    refine ⟨1024 * j.val, ?_, ?_, ?_, ?_, ?_⟩
    · intro hdiv
      have hdvd : pw ∣ 512 := Nat.dvd_of_mod_eq_zero hdiv
      have hdvd2 : pw ∣ 1024 * j.val := hdvd.trans ⟨2 * j.val, by rw [← Nat.mul_assoc]⟩
      obtain ⟨k, hk⟩ := hdvd2
      rw [hk]
      exact Nat.mul_mod_right pw k
    · intro b cell hb hne
      exact hdisj (b, cell.size) (hL b cell hb hne)
    · intro cell hcellbase
      by_cases hfr : cell.state = .freed
      · exact hfr
      · exfalso
        have hmem := hL _ cell hcellbase hfr
        have hd2 := hdisj _ hmem
          have hpos := (hsz _ hmem).1
          rcases hd2 with hle | hle
          · have hle0 : cell.size ≤ 0 := by
              rw [← Nat.add_le_add_iff_left (1024 * j.val)]
              rwa [Nat.add_zero]
            rw [Nat.eq_zero_of_le_zero hle0] at hpos
            exact Nat.lt_irrefl 0 hpos
          · have hle0 : 512 ≤ 0 := by
              rw [← Nat.add_le_add_iff_left (1024 * j.val)]
              rwa [Nat.add_zero]
            exact absurd (Nat.eq_zero_of_le_zero hle0) (Nat.succ_ne_zero 511)
    · have hle1 : 2 * j.val + 1 ≤ 2 * L.length + 2 :=
        Nat.add_le_add (Nat.mul_le_mul (le_refl 2) hj) (Nat.succ_le_succ (Nat.zero_le 1))
      calc 1024 * j.val + 512 = (2 * j.val + 1) * 512 := by
            rw [Nat.mul_comm (2 * j.val + 1) 512, Nat.mul_succ, ← Nat.mul_assoc]
        _ ≤ (2 * L.length + 2) * 512 := Nat.mul_le_mul hle1 (le_refl 512)
        _ ≤ 2 ^ 64 := hfit
    · intro b n hd0
      rw [hdur] at hd0
      cases hd0
  · exfalso
    have hblock : ∀ j : Fin (L.length + 1), ∃ p ∈ L,
        1024 * j.val < p.1 + p.2 ∧ p.1 < 1024 * j.val + 512 := by
      intro j
      have hno : ¬(∀ p ∈ L, p.1 + p.2 ≤ 1024 * j.val ∨ 1024 * j.val + 512 ≤ p.1) :=
        fun h => hgood ⟨j, h⟩
      push_neg at hno
      obtain ⟨p, hp, h1, h2⟩ := hno
      exact ⟨p, hp, h1, h2⟩
    choose g hgL hg1 hg2 using hblock
    have hmaps : Set.MapsTo g ↑(Finset.univ : Finset (Fin (L.length + 1))) ↑L.toFinset := by
      intro x _
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hgL x))
    have hinj : (↑(Finset.univ : Finset (Fin (L.length + 1))) :
        Set (Fin (L.length + 1))).InjOn g := by
      intro j1 _ j2 _ heq
      by_cases hval : j1.val = j2.val
      · exact Fin.ext hval
      · exfalso
        have hlt : j1.val < j2.val ∨ j2.val < j1.val := Nat.lt_or_gt_of_ne hval
        have hsz1 := (hsz _ (hgL j1)).2
        have hsz2 := (hsz _ (hgL j2)).2
        rcases hlt with hlt | hlt
        · have e1 := hg1 j1
          have e2 := hg2 j1
          have e3 := hg1 j2
          have e4 := hg2 j2
          rw [← heq] at e3 e4
          have hle1024 : 1024 * j1.val + 1024 ≤ 1024 * j2.val := by
            have h := Nat.mul_le_mul (le_refl 1024) (succ_le_of_lt hlt)
            rwa [Nat.mul_succ] at h
          have hlt2 : 1024 * j2.val < 1024 * j1.val + 1024 := by
            calc 1024 * j2.val < (g j1).1 + (g j1).2 := e3
              _ < (1024 * j1.val + 512) + 512 := add_lt_add_of_lt_of_le e2 hsz1
              _ ≤ 1024 * j1.val + 1024 := by
                  rw [Nat.add_assoc]
                  exact Nat.add_le_add (le_refl _) (Nat.le_add_right 512 512)
          exact (not_lt.mpr hle1024) hlt2
        · have e1 := hg1 j2
          have e2 := hg2 j2
          have e3 := hg1 j1
          have e4 := hg2 j1
          rw [heq] at e3 e4
          have hle1024 : 1024 * j2.val + 1024 ≤ 1024 * j1.val := by
            have h := Nat.mul_le_mul (le_refl 1024) (succ_le_of_lt hlt)
            rwa [Nat.mul_succ] at h
          have hlt2 : 1024 * j1.val < 1024 * j2.val + 1024 := by
            calc 1024 * j1.val < (g j2).1 + (g j2).2 := e3
              _ < (1024 * j2.val + 512) + 512 := add_lt_add_of_lt_of_le e2 hsz2
              _ ≤ 1024 * j2.val + 1024 := by
                  rw [Nat.add_assoc]
                  exact Nat.add_le_add (le_refl _) (Nat.le_add_right 512 512)
          exact (not_lt.mpr hle1024) hlt2
    have hcard := Finset.card_le_card_of_injOn (s := Finset.univ) (t := L.toFinset) g hmaps hinj
    simp only [Finset.card_univ, Fintype.card_fin, List.toFinset_card_of_nodup hnd] at hcard
    exact Nat.not_succ_le_self L.length hcard

end Gabbro.Core.Goal.M1
