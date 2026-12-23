module

public import Core.Trusted.Platform.Hardware

@[expose] public section

namespace Gabbro.Core.Ref

/-- Moving the key by one step and its offset by `M - d` keeps the value at `d` modulo `M`. -/
theorem shift_mod_eq {M b q d : Nat} (hd : d < M) : (b + (M - d) + (q + d)) % M = (b + q) % M := by
  have h : b + (M - d) + (q + d) = b + q + M := by omega
  rw [h, Nat.add_mod_right]

/-- The same move changes the value at every other datum `d'` modulo `M`. -/
theorem shift_mod_ne {M b q d d' : Nat} (hne : d ≠ d') (hd : d < M) (hd' : d' < M) :
    (b + (M - d) + (q + d')) % M ≠ (b + q) % M := by
  intro h
  have h0 := Nat.sub_mod_eq_zero_of_mod_eq h
  have ht : b + (M - d) + (q + d') - (b + q) = M - d + d' := by omega
  rw [ht] at h0
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
  match k with
  | 0 => rw [Nat.mul_zero] at hk; omega
  | 1 => rw [Nat.mul_one] at hk; exact hne (Nat.le_antisymm (by omega) (by omega))
  | k + 2 =>
    have h2 : M + M ≤ M * (k + 2) := Nat.mul_two M ▸ Nat.mul_le_mul_left M (Nat.le_add_left 2 k)
    rw [← hk] at h2
    clear hk
    omega

/-- The cryptographic premise bundle holds jointly: pairing as the key store, and `(a + b * d) % 2 ^ 64` as the keyed
    hash under the key of the pair `(a, b)`. Any output is reached at `b = 0`; the key `(a + 2 ^ 64 - d, b + 1)`
    modulo `2 ^ 64` agrees at `d` and differs at every other datum by its distance from `d`. -/
theorem Hw.CryptoOk_erfuellbar : ∃ h : Hw, h.CryptoOk := by
  have hmod : ∀ a b d : Nat, (a % 2 ^ 64 + b % 2 ^ 64 * d) % 2 ^ 64 = (a + b * d) % 2 ^ 64 := by
    intro a b d
    rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  refine ⟨{ hwZero with
      hash := Nat.pair, keyOf := Nat.pair,
      mac := fun k d => ((Nat.unpair k).1 + (Nat.unpair k).2 * d) % 2 ^ 64 }, ?_, ?_, ?_⟩
  · intro d₁ d₂ b g _ _ _ _
    refine ⟨(b + g * d₂) % 2 ^ 64, 0, Nat.mod_lt _ (Nat.two_pow_pos 64), Nat.two_pow_pos 64, ?_⟩
    simp only [Nat.unpair_pair, Nat.zero_mul, Nat.add_zero, Nat.mod_mod]
  · intro b g b' g' _ _ _ _ h
    exact Nat.pair_eq_pair.mp h
  · intro b g d d' _ _ hne hd hd'
    refine ⟨(b + (2 ^ 64 - d)) % 2 ^ 64, (g + 1) % 2 ^ 64, Nat.mod_lt _ (Nat.two_pow_pos 64),
      Nat.mod_lt _ (Nat.two_pow_pos 64), ?_, ?_⟩
    · simp only [Nat.unpair_pair, Nat.mod_mod, hmod, Nat.add_mul, Nat.one_mul]
      exact shift_mod_eq hd
    · simp only [Nat.unpair_pair, Nat.mod_mod, hmod, Nat.add_mul, Nat.one_mul]
      exact shift_mod_ne hne hd hd'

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

/-- Row 28 says nothing of the word a program reads from a clock, but that it is zero before the first step: a register
    keeps the reading modulo `2 ^ 64` (`Ctl.set`), and some clock of the row shows any chosen word after any steps. So
    on A too the words two reads find may go down, and no order of them can be asked of an image. -/
theorem catalogue_monotonicClock_any (f : List (Nat × Nat) → Nat) :
    ∃ h : Hw, h.PlatformOk ∧ (catalogue 28).holds h ∧ ∀ tl, tl ≠ [] → h.wall tl % 2 ^ 64 = f tl % 2 ^ 64 := by
  obtain ⟨h, hh⟩ := Hw.CryptoOk_erfuellbar
  let sum : List (Nat × Nat) → Nat := fun tl => tl.foldl (fun acc p => acc + p.2 + 1) 0
  have hs : ∀ tl x, sum (tl ++ [x]) = sum tl + x.2 + 1 := fun tl x => by
    show (tl ++ [x]).foldl (fun acc p => acc + p.2 + 1) 0 = _
    rw [List.foldl_append]
    rfl
  refine ⟨{ h with pageWords := 512, dur := fun _ _ _ => 1,
                   wall := fun tl => if tl = [] then 0 else sum tl * 2 ^ 64 + f tl % 2 ^ 64 },
    ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one⟩, ⟨rfl, fun tl x => ?_⟩, fun tl ht => ?_⟩
  · show (if tl = [] then 0 else sum tl * 2 ^ 64 + f tl % 2 ^ 64) + x.2 ≤
      if tl ++ [x] = [] then 0 else sum (tl ++ [x]) * 2 ^ 64 + f (tl ++ [x]) % 2 ^ 64
    rw [if_neg (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)), hs]
    have h1 : (if tl = [] then 0 else sum tl * 2 ^ 64 + f tl % 2 ^ 64) ≤ sum tl * 2 ^ 64 + 2 ^ 64 := by
      split
      · exact Nat.zero_le _
      · exact Nat.add_le_add_left (Nat.le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 64))) _
    refine Nat.le_trans (Nat.add_le_add h1 (Nat.le_mul_of_pos_right x.2 (Nat.two_pow_pos 64))) ?_
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_right_comm]
    exact Nat.le_add_right _ _
  · show (if tl = [] then 0 else sum tl * 2 ^ 64 + f tl % 2 ^ 64) % 2 ^ 64 = _
    rw [if_neg ht, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_mod]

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
