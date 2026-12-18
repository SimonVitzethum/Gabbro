module

public import Core.Trusted.Platform.Hardware

@[expose] public section

namespace Gabbro.Core.Ref

/-- The cryptographic premise bundle holds jointly: pairing as the key store (a key's number read as
    the triple of its two unpaired parts), with the keyed hash
    `(a + b * d + c * d * d) % 2 ^ 64` of the triple `(a, b, c)` the key number decodes to, satisfies
    every clause of `CryptoOk` (row 23): ranges over issued keys agree at every datum (clause one,
    attained at `c = 0`), another key agrees at a datum (clause two, `b + 1` against an adjusted `a`),
    key numbers are distinct (clause three, pairing), and clause four holds over the observable output
    modulo `2 ^ 64` by the same `b + 1` adjustment, which moves the value at a second datum by its
    distance. The unkeyed hash is pairing, used by no clause of `CryptoOk`. -/
theorem Hw.CryptoOk_erfuellbar : ∃ h : Hw, h.CryptoOk := by
  have hunpair2 : ∀ b g : Nat, ∃ a0 b0 c0, Nat.pair b g = Nat.pair a0 (Nat.pair b0 c0) := by
    intro b g
    exact ⟨(Nat.unpair (Nat.pair b g)).1, (Nat.unpair (Nat.unpair (Nat.pair b g)).2).1,
      (Nat.unpair (Nat.unpair (Nat.pair b g)).2).2, by simp only [Nat.pair_unpair]⟩
  have hM : 0 < 2 ^ 64 := pow_pos (by norm_num) 64
  have hne_mod : ∀ S t : Nat, 0 < t → t < 2 ^ 64 → (S + t) % 2 ^ 64 ≠ S % 2 ^ 64 := by
    intro S t ht0 htM heq
    have hr : S % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ hM
    rw [Nat.add_mod, Nat.mod_eq_of_lt htM] at heq
    by_cases hlt : S % 2 ^ 64 + t < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hlt] at heq
      omega
    · have heq2 : (S % 2 ^ 64 + t) % 2 ^ 64 = S % 2 ^ 64 + t - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod (by omega : 2 ^ 64 ≤ S % 2 ^ 64 + t),
          Nat.mod_eq_of_lt (by omega : S % 2 ^ 64 + t - 2 ^ 64 < 2 ^ 64)]
      omega
  refine ⟨{ dur := fun _ _ _ => 0, timingCell := fun _ _ => 0, touch := fun _ _ _ => 0, wall := fun _ => 0,
            isolated := fun _ => false, hash := Nat.pair, confined := fun _ => false, faults := false,
            cpuFaults := false, crashes := false, mca := false, outsideTouches := fun _ => true,
            specBarrier := false,
            mac := fun k d => ((Nat.unpair k).1 + (Nat.unpair (Nat.unpair k).2).1 * d +
              (Nat.unpair (Nat.unpair k).2).2 * d * d) % 2 ^ 64,
            keyOf := Nat.pair }, ?_, ?_, ?_, ?_⟩
  · -- perfect secrecy: reach the target output at `d₁` under a key with `b = c = 0`, `a` the target
    intro d₁ d₂ b g
    obtain ⟨a0, b0, c0, hK0⟩ := hunpair2 b g
    refine ⟨(Nat.unpair (Nat.pair ((a0 + b0 * d₂ + c0 * d₂ * d₂) % 2 ^ 64) (Nat.pair 0 0))).1,
      (Nat.unpair (Nat.pair ((a0 + b0 * d₂ + c0 * d₂ * d₂) % 2 ^ 64) (Nat.pair 0 0))).2, ?_⟩
    dsimp only
    rw [Nat.pair_unpair, hK0]
    simp only [Nat.unpair_pair, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.mod_mod]
  · intro b g d
    obtain ⟨a0, b0, c0, hK0⟩ := hunpair2 b g
    have hdiv := Nat.div_add_mod d (2 ^ 64)
    have hmodlt : d % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ hM
    have hS : (a0 + (2 ^ 64 - d % 2 ^ 64)) + (b0 + 1) * d + c0 * d * d =
        (a0 + b0 * d + c0 * d * d) + (2 ^ 64 * (d / 2 ^ 64) + 2 ^ 64) := by
      simp only [add_mul, one_mul]
      omega
    refine ⟨(Nat.unpair (Nat.pair (a0 + (2 ^ 64 - d % 2 ^ 64)) (Nat.pair (b0 + 1) c0))).1,
      (Nat.unpair (Nat.pair (a0 + (2 ^ 64 - d % 2 ^ 64)) (Nat.pair (b0 + 1) c0))).2, ?_, ?_⟩
    · dsimp only
      rw [Nat.pair_unpair, hK0]
      intro hEq
      have h3 := (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp hEq).2).1
      omega
    · dsimp only
      rw [Nat.pair_unpair, hK0]
      simp only [Nat.unpair_pair]
      rw [hS]
      simp only [Nat.add_mod, Nat.mul_mod_left, Nat.mod_self, Nat.add_zero, Nat.zero_add, Nat.mod_mod]
  · intro b g b' g' h
    have h2 : Nat.pair b g = Nat.pair b' g' := h
    exact Nat.pair_eq_pair.mp h2
  · -- observable difference: move `b` by one and compensate `a` at `d`; at `d'` the value moves by
    -- the distance of the data, which is below `2 ^ 64` and nonzero, hence also modulo `2 ^ 64`
    intro b g d d' hd hdlt hd'lt
    obtain ⟨a0, b0, c0, hK0⟩ := hunpair2 b g
    have hSd : (a0 + (2 ^ 64 - d)) + (b0 + 1) * d + c0 * d * d =
        (a0 + b0 * d + c0 * d * d) + 2 ^ 64 := by
      simp only [add_mul, one_mul]
      omega
    have hne' : ((a0 + (2 ^ 64 - d)) + (b0 + 1) * d' + c0 * d' * d') % 2 ^ 64 ≠
        (a0 + b0 * d' + c0 * d' * d') % 2 ^ 64 := by
      by_cases hle : d ≤ d'
      · have hSd' : (a0 + (2 ^ 64 - d)) + (b0 + 1) * d' + c0 * d' * d' =
            (a0 + b0 * d' + c0 * d' * d') + (2 ^ 64 + (d' - d)) := by
          simp only [add_mul, one_mul]
          omega
        rw [hSd']
        have h1 : (a0 + b0 * d' + c0 * d' * d') + (2 ^ 64 + (d' - d)) =
            ((a0 + b0 * d' + c0 * d' * d') + (d' - d)) + 2 ^ 64 := by omega
        rw [h1, Nat.add_mod_right]
        exact hne_mod _ _ (by omega) (by omega)
      · have hSd' : (a0 + (2 ^ 64 - d)) + (b0 + 1) * d' + c0 * d' * d' =
            (a0 + b0 * d' + c0 * d' * d') + (2 ^ 64 - (d - d')) := by
          simp only [add_mul, one_mul]
          omega
        rw [hSd']
        exact hne_mod _ _ (by omega) (by omega)
    refine ⟨(Nat.unpair (Nat.pair (a0 + (2 ^ 64 - d)) (Nat.pair (b0 + 1) c0))).1,
      (Nat.unpair (Nat.pair (a0 + (2 ^ 64 - d)) (Nat.pair (b0 + 1) c0))).2, ?_, ?_⟩
    · dsimp only
      rw [Nat.pair_unpair, hK0]
      simp only [Nat.unpair_pair, Nat.mod_mod]
      rw [hSd]
      simp only [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
    · dsimp only
      rw [Nat.pair_unpair, hK0]
      simp only [Nat.unpair_pair, Nat.mod_mod]
      exact hne'

/-- The platform premise bundle holds jointly: a hardware choice at a 512-word page, unit durations
    and the summed timeline as its clock (`CryptoOk` is row 23 now, no part of `PlatformOk`). -/
theorem Hw.PlatformOk_erfuellbar : ∃ h : Hw, h.PlatformOk := by
  obtain ⟨h, _⟩ := Hw.CryptoOk_erfuellbar
  refine ⟨{ h with pageWords := 512, dur := fun _ _ _ => 1,
    wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, dmaCoherent := true,
    iommuFlushOnRevoke := true, persistAtomic8 := true }, ⟨9, by decide, rfl⟩,
    fun _ _ _ => Nat.zero_lt_one, rfl, ?_⟩
  intro tl x
  show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
  rw [List.foldl_append]
  exact Nat.le_refl _

/-- Row 18 is satisfiable together with the platform premises: `PlatformOk` does not mention the field,
    so the platform witness with `imageIntact` set holds both. -/
theorem Hw.PlatformOk_imageIntact_erfuellbar : ∃ h : Hw, h.PlatformOk ∧ h.imageIntact = true := by
  obtain ⟨h, hh⟩ := Hw.PlatformOk_erfuellbar
  exact ⟨{ h with imageIntact := true }, hh, rfl⟩

/-- Row 23 is satisfiable together with the platform premises: the `CryptoOk` witness at a 512-word
    page, unit durations and the summed timeline as its clock. -/
theorem catalogue_crypto_erfuellbar :
    ∃ h : Hw, h.PlatformOk ∧ (catalogue 23).holds h := by
  obtain ⟨h, hh⟩ := Hw.CryptoOk_erfuellbar
  refine ⟨{ h with pageWords := 512, dur := fun _ _ _ => 1,
    wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, dmaCoherent := true,
    iommuFlushOnRevoke := true, persistAtomic8 := true }, ⟨⟨9, by decide, rfl⟩,
    fun _ _ _ => Nat.zero_lt_one, rfl, ?_⟩, hh⟩
  intro tl x
  show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
  rw [List.foldl_append]
  exact Nat.le_refl _

/-- The page-bound row is satisfiable together with the platform premises: the platform witness has 512-word pages,
    so it satisfies the bound `2 ^ 9` (row `32 * 9 + 16`), and no bound below its page size. -/
theorem catalogue_pageBound_erfuellbar :
    ∃ h : Hw, h.PlatformOk ∧ (catalogue (32 * 9 + 16)).holds h ∧ ¬ (catalogue (32 * 8 + 16)).holds h := by
  obtain ⟨h, _⟩ := Hw.CryptoOk_erfuellbar
  refine ⟨{ h with pageWords := 512, dur := fun _ _ _ => 1, wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, dmaCoherent := true, iommuFlushOnRevoke := true, persistAtomic8 := true },
    ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one, rfl, ?_⟩, ?_, ?_⟩
  · intro tl x
    show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
    rw [List.foldl_append]
    exact Nat.le_refl _
  · show (512 : Nat) ≤ 2 ^ 9
    omega
  · show ¬ (512 : Nat) ≤ 2 ^ 8
    omega

end Gabbro.Core.Ref
