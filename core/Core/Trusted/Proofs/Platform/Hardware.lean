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
  have hM : 0 < 2 ^ 64 := Nat.two_pow_pos 64
  have hne_mod : ∀ S t : Nat, 0 < t → t < 2 ^ 64 → (S + t) % 2 ^ 64 ≠ S % 2 ^ 64 := by
    intro S t ht0 htM heq
    have hr : S % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ hM
    rw [Nat.add_mod, Nat.mod_eq_of_lt htM] at heq
    by_cases hlt : S % 2 ^ 64 + t < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hlt] at heq
      have heq' : S % 2 ^ 64 + t = S % 2 ^ 64 + 0 := by
        rw [Nat.add_zero]
        exact heq
      exact absurd (Nat.add_left_cancel heq') (Nat.ne_of_gt ht0)
    · have hle : 2 ^ 64 ≤ S % 2 ^ 64 + t := Nat.le_of_not_lt hlt
      have heq2 : (S % 2 ^ 64 + t) % 2 ^ 64 = S % 2 ^ 64 + t - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod hle]
        apply Nat.mod_eq_of_lt
        have h1 : S % 2 ^ 64 + t - 2 ^ 64 ≤ 2 ^ 64 + t - 2 ^ 64 :=
          Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.le_of_lt hr) t) _
        rw [Nat.add_sub_cancel_left] at h1
        exact lt_of_le_of_lt h1 htM
      rw [heq2] at heq
      have h3 : S % 2 ^ 64 + t = S % 2 ^ 64 + 2 ^ 64 := by
        calc S % 2 ^ 64 + t = (S % 2 ^ 64 + t - 2 ^ 64) + 2 ^ 64 :=
              (Nat.sub_add_cancel hle).symm
          _ = S % 2 ^ 64 + 2 ^ 64 := by rw [heq]
      exact absurd (Nat.add_left_cancel h3) (Nat.ne_of_lt htM)
  refine ⟨{ dur := fun _ _ _ => 0, timingCell := fun _ => 0, touch := fun _ _ _ => 0, wall := fun _ => 0,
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
    have hA : (2 ^ 64 - d % 2 ^ 64) + d = 2 ^ 64 * (d / 2 ^ 64) + 2 ^ 64 := by
      calc (2 ^ 64 - d % 2 ^ 64) + d
          = (2 ^ 64 - d % 2 ^ 64) + (2 ^ 64 * (d / 2 ^ 64) + d % 2 ^ 64) := by
            rw [hdiv]
        _ = ((2 ^ 64 - d % 2 ^ 64) + d % 2 ^ 64) + 2 ^ 64 * (d / 2 ^ 64) := by
            rw [Nat.add_comm (2 ^ 64 * (d / 2 ^ 64)) (d % 2 ^ 64), ← Nat.add_assoc]
        _ = 2 ^ 64 + 2 ^ 64 * (d / 2 ^ 64) := by
            rw [Nat.sub_add_cancel (Nat.le_of_lt hmodlt)]
        _ = 2 ^ 64 * (d / 2 ^ 64) + 2 ^ 64 := Nat.add_comm _ _
    have hS : (a0 + (2 ^ 64 - d % 2 ^ 64)) + (b0 + 1) * d + c0 * d * d =
        (a0 + b0 * d + c0 * d * d) + (2 ^ 64 * (d / 2 ^ 64) + 2 ^ 64) := by
      simp only [Nat.add_mul, Nat.one_mul]
      calc a0 + (2 ^ 64 - d % 2 ^ 64) + (b0 * d + d) + c0 * d * d
          = (a0 + (2 ^ 64 - d % 2 ^ 64) + d) + (b0 * d + c0 * d * d) := by
            rw [Nat.add_assoc (a0 + (2 ^ 64 - d % 2 ^ 64)) (b0 * d + d) (c0 * d * d),
              Nat.add_assoc (b0 * d) d (c0 * d * d), Nat.add_left_comm (b0 * d) d (c0 * d * d),
              ← Nat.add_assoc (a0 + (2 ^ 64 - d % 2 ^ 64)) d (b0 * d + c0 * d * d)]
        _ = (a0 + (2 ^ 64 * (d / 2 ^ 64) + 2 ^ 64)) + (b0 * d + c0 * d * d) := by
            rw [Nat.add_assoc a0 (2 ^ 64 - d % 2 ^ 64) d, hA]
        _ = (b0 * d + c0 * d * d) + (a0 + (2 ^ 64 * (d / 2 ^ 64) + 2 ^ 64)) :=
            Nat.add_comm _ _
        _ = a0 + b0 * d + c0 * d * d + (2 ^ 64 * (d / 2 ^ 64) + 2 ^ 64) := by
            rw [← Nat.add_assoc (b0 * d + c0 * d * d) a0 (2 ^ 64 * (d / 2 ^ 64) + 2 ^ 64),
              Nat.add_comm (b0 * d + c0 * d * d) a0,
              ← Nat.add_assoc a0 (b0 * d) (c0 * d * d)]
    refine ⟨(Nat.unpair (Nat.pair (a0 + (2 ^ 64 - d % 2 ^ 64)) (Nat.pair (b0 + 1) c0))).1,
      (Nat.unpair (Nat.pair (a0 + (2 ^ 64 - d % 2 ^ 64)) (Nat.pair (b0 + 1) c0))).2, ?_, ?_⟩
    · dsimp only
      rw [Nat.pair_unpair, hK0]
      intro hEq
      have h3 := (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp hEq).2).1
      exact Nat.succ_ne_self b0 h3
    · dsimp only
      rw [Nat.pair_unpair, hK0]
      simp only [Nat.unpair_pair]
      rw [hS, ← Nat.add_assoc (a0 + b0 * d + c0 * d * d) (2 ^ 64 * (d / 2 ^ 64)) (2 ^ 64),
        Nat.add_mod_right, Nat.add_mul_mod_self_left]
  · intro b g b' g' h
    have h2 : Nat.pair b g = Nat.pair b' g' := h
    exact Nat.pair_eq_pair.mp h2
  · -- observable difference: move `b` by one and compensate `a` at `d`; at `d'` the value moves by
    -- the distance of the data, which is below `2 ^ 64` and nonzero, hence also modulo `2 ^ 64`
    intro b g d d' hd hdlt hd'lt
    obtain ⟨a0, b0, c0, hK0⟩ := hunpair2 b g
    have hSd : (a0 + (2 ^ 64 - d)) + (b0 + 1) * d + c0 * d * d =
        (a0 + b0 * d + c0 * d * d) + 2 ^ 64 := by
      simp only [Nat.add_mul, Nat.one_mul]
      calc a0 + (2 ^ 64 - d) + (b0 * d + d) + c0 * d * d
          = (a0 + (2 ^ 64 - d) + d) + (b0 * d + c0 * d * d) := by
            rw [Nat.add_assoc (a0 + (2 ^ 64 - d)) (b0 * d + d) (c0 * d * d),
              Nat.add_assoc (b0 * d) d (c0 * d * d), Nat.add_left_comm (b0 * d) d (c0 * d * d),
              ← Nat.add_assoc (a0 + (2 ^ 64 - d)) d (b0 * d + c0 * d * d)]
        _ = (a0 + 2 ^ 64) + (b0 * d + c0 * d * d) := by
            rw [Nat.add_assoc a0 (2 ^ 64 - d) d, Nat.sub_add_cancel (Nat.le_of_lt hdlt)]
        _ = a0 + b0 * d + c0 * d * d + 2 ^ 64 := by
            rw [Nat.add_comm (a0 + 2 ^ 64) (b0 * d + c0 * d * d),
              ← Nat.add_assoc (b0 * d + c0 * d * d) a0 (2 ^ 64),
              Nat.add_comm (b0 * d + c0 * d * d) a0,
              ← Nat.add_assoc a0 (b0 * d) (c0 * d * d)]
    have hne' : ((a0 + (2 ^ 64 - d)) + (b0 + 1) * d' + c0 * d' * d') % 2 ^ 64 ≠
        (a0 + b0 * d' + c0 * d' * d') % 2 ^ 64 := by
      by_cases hle : d ≤ d'
      · have hdd : d < d' := lt_of_le_of_ne hle hd
        have hA' : (2 ^ 64 - d) + d' = 2 ^ 64 + (d' - d) := by
          calc (2 ^ 64 - d) + d' = (2 ^ 64 - d) + (d + (d' - d)) := by
                rw [Nat.add_sub_cancel' hle]
            _ = ((2 ^ 64 - d) + d) + (d' - d) := (Nat.add_assoc _ _ _).symm
            _ = 2 ^ 64 + (d' - d) := by
                rw [Nat.sub_add_cancel (Nat.le_of_lt hdlt)]
        have hSd' : (a0 + (2 ^ 64 - d)) + (b0 + 1) * d' + c0 * d' * d' =
            (a0 + b0 * d' + c0 * d' * d') + (2 ^ 64 + (d' - d)) := by
          simp only [Nat.add_mul, Nat.one_mul]
          calc a0 + (2 ^ 64 - d) + (b0 * d' + d') + c0 * d' * d'
              = (a0 + (2 ^ 64 - d) + d') + (b0 * d' + c0 * d' * d') := by
                rw [Nat.add_assoc (a0 + (2 ^ 64 - d)) (b0 * d' + d') (c0 * d' * d'),
                  Nat.add_assoc (b0 * d') d' (c0 * d' * d'),
                  Nat.add_left_comm (b0 * d') d' (c0 * d' * d'),
                  ← Nat.add_assoc (a0 + (2 ^ 64 - d)) d' (b0 * d' + c0 * d' * d')]
            _ = (a0 + (2 ^ 64 + (d' - d))) + (b0 * d' + c0 * d' * d') := by
                rw [Nat.add_assoc a0 (2 ^ 64 - d) d', hA']
            _ = a0 + b0 * d' + c0 * d' * d' + (2 ^ 64 + (d' - d)) := by
                rw [Nat.add_comm (a0 + (2 ^ 64 + (d' - d))) (b0 * d' + c0 * d' * d'),
                  ← Nat.add_assoc (b0 * d' + c0 * d' * d') a0 (2 ^ 64 + (d' - d)),
                  Nat.add_comm (b0 * d' + c0 * d' * d') a0,
                  ← Nat.add_assoc a0 (b0 * d') (c0 * d' * d')]
        rw [hSd']
        have h1 : (a0 + b0 * d' + c0 * d' * d') + (2 ^ 64 + (d' - d)) =
            ((a0 + b0 * d' + c0 * d' * d') + (d' - d)) + 2 ^ 64 := by
          rw [← Nat.add_assoc _ _ _, Nat.add_right_comm]
        rw [h1, Nat.add_mod_right]
        exact hne_mod _ _ (Nat.sub_pos_of_lt hdd)
          (lt_of_le_of_lt (Nat.sub_le d' d) hd'lt)
      · have hdd : d' < d := lt_of_le_of_ne (Nat.le_of_not_le hle) (fun h => hd h.symm)
        have hA' : (2 ^ 64 - d) + d' = 2 ^ 64 - (d - d') := by
          have key : ((2 ^ 64 - d) + d') + (d - d') = 2 ^ 64 := by
            calc ((2 ^ 64 - d) + d') + (d - d')
                = (2 ^ 64 - d) + (d' + (d - d')) := Nat.add_assoc _ _ _
              _ = (2 ^ 64 - d) + d := by rw [Nat.add_sub_cancel' (Nat.le_of_lt hdd)]
              _ = 2 ^ 64 := Nat.sub_add_cancel (Nat.le_of_lt hdlt)
          have key2 : (2 ^ 64 - (d - d')) + (d - d') = 2 ^ 64 :=
            Nat.sub_add_cancel (le_trans (Nat.sub_le d d') (Nat.le_of_lt hdlt))
          exact Nat.add_right_cancel (key.trans key2.symm)
        have hSd' : (a0 + (2 ^ 64 - d)) + (b0 + 1) * d' + c0 * d' * d' =
            (a0 + b0 * d' + c0 * d' * d') + (2 ^ 64 - (d - d')) := by
          simp only [Nat.add_mul, Nat.one_mul]
          calc a0 + (2 ^ 64 - d) + (b0 * d' + d') + c0 * d' * d'
              = (a0 + (2 ^ 64 - d) + d') + (b0 * d' + c0 * d' * d') := by
                rw [Nat.add_assoc (a0 + (2 ^ 64 - d)) (b0 * d' + d') (c0 * d' * d'),
                  Nat.add_assoc (b0 * d') d' (c0 * d' * d'),
                  Nat.add_left_comm (b0 * d') d' (c0 * d' * d'),
                  ← Nat.add_assoc (a0 + (2 ^ 64 - d)) d' (b0 * d' + c0 * d' * d')]
            _ = (a0 + (2 ^ 64 - (d - d'))) + (b0 * d' + c0 * d' * d') := by
                rw [Nat.add_assoc a0 (2 ^ 64 - d) d', hA']
            _ = a0 + b0 * d' + c0 * d' * d' + (2 ^ 64 - (d - d')) := by
                rw [Nat.add_comm (a0 + (2 ^ 64 - (d - d'))) (b0 * d' + c0 * d' * d'),
                  ← Nat.add_assoc (b0 * d' + c0 * d' * d') a0 (2 ^ 64 - (d - d')),
                  Nat.add_comm (b0 * d' + c0 * d' * d') a0,
                  ← Nat.add_assoc a0 (b0 * d') (c0 * d' * d')]
        rw [hSd']
        refine hne_mod _ _ ?_ ?_
        · exact Nat.sub_pos_of_lt (lt_of_le_of_lt (Nat.sub_le d d') hdlt)
        · exact Nat.sub_lt hM (Nat.sub_pos_of_lt hdd)
    refine ⟨(Nat.unpair (Nat.pair (a0 + (2 ^ 64 - d)) (Nat.pair (b0 + 1) c0))).1,
      (Nat.unpair (Nat.pair (a0 + (2 ^ 64 - d)) (Nat.pair (b0 + 1) c0))).2, ?_, ?_⟩
    · dsimp only
      rw [Nat.pair_unpair, hK0]
      simp only [Nat.unpair_pair, Nat.mod_mod]
      rw [hSd, Nat.add_mod_right]
    · dsimp only
      rw [Nat.pair_unpair, hK0]
      simp only [Nat.unpair_pair, Nat.mod_mod]
      exact hne'

/-- The platform premise bundle holds jointly: a hardware choice at a 512-word page, unit durations
    and the summed timeline as its clock (`CryptoOk` is row 23 now, no part of `PlatformOk`). -/
theorem Hw.PlatformOk_erfuellbar : ∃ h : Hw, h.PlatformOk := by
  obtain ⟨h, _⟩ := Hw.CryptoOk_erfuellbar
  exact ⟨{ h with pageWords := 512, dur := fun _ _ _ => 1, wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, dmaCoherent := true, iommuFlushOnRevoke := true, persistAtomic8 := true }, ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one⟩⟩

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
  exact ⟨{ h with pageWords := 512, dur := fun _ _ _ => 1, wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, dmaCoherent := true, iommuFlushOnRevoke := true, persistAtomic8 := true }, ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one⟩, hh⟩

/-- The page-bound row is satisfiable together with the platform premises: the platform witness has 512-word pages,
    so it satisfies the bound `2 ^ 9` (row `32 * 9 + 16`), and no bound below its page size. -/
theorem catalogue_pageBound_erfuellbar :
    ∃ h : Hw, h.PlatformOk ∧ (catalogue (32 * 9 + 16)).holds h ∧ ¬ (catalogue (32 * 8 + 16)).holds h := by
  obtain ⟨h, _⟩ := Hw.CryptoOk_erfuellbar
  refine ⟨{ h with pageWords := 512, dur := fun _ _ _ => 1, wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, dmaCoherent := true, iommuFlushOnRevoke := true, persistAtomic8 := true },
    ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one⟩, ?_, ?_⟩
  · show (512 : Nat) ≤ 2 ^ 9
    omega
  · show ¬ (512 : Nat) ≤ 2 ^ 8
    omega

/-- Row 28 (`monotonicClock`) is satisfiable with the platform premises: the summed timeline clock. -/
theorem catalogue_monotonicClock_erfuellbar :
    ∃ h : Hw, h.PlatformOk ∧ (catalogue 28).holds h := by
  obtain ⟨h, hh⟩ := Hw.CryptoOk_erfuellbar
  refine ⟨{ h with pageWords := 512, dur := fun _ _ _ => 1, wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0 },
    ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one⟩, rfl, ?_⟩
  intro tl x
  show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
  rw [List.foldl_append]
  exact Nat.le_refl _

/-- Row 29 (`stableHw`) is satisfiable with the platform premises. -/
theorem catalogue_stableHw_erfuellbar :
    ∃ h : Hw, h.PlatformOk ∧ (catalogue 29).holds h := by
  obtain ⟨h, hh⟩ := Hw.CryptoOk_erfuellbar
  exact ⟨{ h with pageWords := 512, dur := fun _ _ _ => 1, stableHw := true },
    ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one⟩, rfl⟩

/-- Row 24 (`noUndeclaredAccess`) is satisfiable with the platform premises. -/
theorem catalogue_noUndeclaredAccess_erfuellbar :
    ∃ h : Hw, h.PlatformOk ∧ (catalogue 24).holds h := by
  obtain ⟨h, hh⟩ := Hw.CryptoOk_erfuellbar
  exact ⟨{ h with pageWords := 512, dur := fun _ _ _ => 1, noUndeclaredAccess := true },
    ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one⟩, rfl⟩

/-- Row 25 (`residentPrivate`) is satisfiable with the platform premises. -/
theorem catalogue_residentPrivate_erfuellbar :
    ∃ h : Hw, h.PlatformOk ∧ (catalogue 25).holds h := by
  obtain ⟨h, hh⟩ := Hw.CryptoOk_erfuellbar
  exact ⟨{ h with pageWords := 512, dur := fun _ _ _ => 1, residentPrivate := true },
    ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one⟩, rfl⟩

/-- Row 26 (`noPhysicalObservation`) is satisfiable with the platform premises. -/
theorem catalogue_noPhysicalObservation_erfuellbar :
    ∃ h : Hw, h.PlatformOk ∧ (catalogue 26).holds h := by
  obtain ⟨h, hh⟩ := Hw.CryptoOk_erfuellbar
  exact ⟨{ h with pageWords := 512, dur := fun _ _ _ => 1, noPhysicalObservation := true },
    ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one⟩, rfl⟩

/-- Row 27 (`noRestore`) is satisfiable with the platform premises. -/
theorem catalogue_noRestore_erfuellbar :
    ∃ h : Hw, h.PlatformOk ∧ (catalogue 27).holds h := by
  obtain ⟨h, hh⟩ := Hw.CryptoOk_erfuellbar
  exact ⟨{ h with pageWords := 512, dur := fun _ _ _ => 1, noRestore := true },
    ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one⟩, rfl⟩

/-- Row 30 (`noPartialReset`) is satisfiable with the platform premises. -/
theorem catalogue_noPartialReset_erfuellbar :
    ∃ h : Hw, h.PlatformOk ∧ (catalogue 30).holds h := by
  obtain ⟨h, hh⟩ := Hw.CryptoOk_erfuellbar
  exact ⟨{ h with pageWords := 512, dur := fun _ _ _ => 1, noPartialReset := true },
    ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one⟩, rfl⟩

/-- Row 31 (`zeroesFresh`) is satisfiable with the platform premises. -/
theorem catalogue_zeroesFresh_erfuellbar :
    ∃ h : Hw, h.PlatformOk ∧ (catalogue 31).holds h := by
  obtain ⟨h, hh⟩ := Hw.CryptoOk_erfuellbar
  exact ⟨{ h with pageWords := 512, dur := fun _ _ _ => 1, zeroesFresh := true },
    ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one⟩, rfl⟩

/-- Rows 1 and 2 with the partitioned shared memory system are satisfiable with the platform premises. -/
theorem catalogue_isolatedPartitioned_erfuellbar :
    ∃ h : Hw, h.PlatformOk ∧ (catalogue 1).holds h ∧ (catalogue 2).holds h := by
  obtain ⟨h0, hh0⟩ := Hw.PlatformOk_erfuellbar
  exact ⟨{ h0 with isolated := (fun _ => true), memPartitioned := (fun _ => true),
                   corePartitioned := (fun _ => true),
                   timingCell := (fun d => d), outsideTouches := (fun _ => false) },
    hh0, ⟨rfl, rfl, rfl⟩, fun d hd => hd, rfl, rfl, rfl⟩

end Gabbro.Core.Ref
