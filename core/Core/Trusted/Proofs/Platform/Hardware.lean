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
  exact ⟨{ h with
      pageWords := 512, dur := fun _ _ _ => 1, wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0,
      dmaCoherent := true, iommuFlushOnRevoke := true, persistAtomic8 := true }, ⟨⟨9, by decide, rfl⟩,
          fun _ _ _ => Nat.zero_lt_one⟩⟩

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
  exact ⟨{ h with
      pageWords := 512, dur := fun _ _ _ => 1, wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0,
      dmaCoherent := true, iommuFlushOnRevoke := true, persistAtomic8 := true }, ⟨⟨9, by decide, rfl⟩,
          fun _ _ _ => Nat.zero_lt_one⟩, hh⟩

/-- The page-bound row is satisfiable together with the platform premises: the platform witness has 512-word pages,
    so it satisfies the bound `2 ^ 9` (row `32 * 9 + 16`), and no bound below its page size. -/
theorem catalogue_pageBound_erfuellbar :
    ∃ h : Hw, h.PlatformOk ∧ (catalogue (32 * 9 + 16)).holds h ∧ ¬ (catalogue (32 * 8 + 16)).holds h := by
  obtain ⟨h, _⟩ := Hw.CryptoOk_erfuellbar
  refine ⟨{ h with
      pageWords := 512, dur := fun _ _ _ => 1, wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0,
      dmaCoherent := true, iommuFlushOnRevoke := true, persistAtomic8 := true },
    ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one⟩, ?_, ?_⟩
  · show (512 : Nat) ≤ 2 ^ 9
    omega
  · show ¬ (512 : Nat) ≤ 2 ^ 8
    omega

/-- Row 5 (cycles independent of the data) is satisfiable with the platform premises, with row 37 (a cycle takes one
    time) and without it: neither row holds the other. -/
theorem catalogue_dataTime_erfuellbar (b : Bool) :
    ∃ h : Hw, h.PlatformOk ∧ (catalogue 5).holds h ∧ ((catalogue 37).holds h ↔ b = true) := by
  obtain ⟨h, _⟩ := Hw.PlatformOk_erfuellbar
  exact ⟨{ h with
      pageWords := 512, dur := fun _ _ _ => 1, touch := fun _ _ _ => 0, fixedFreq := b,
      dmaCoherent := true, iommuFlushOnRevoke := true, persistAtomic8 := true },
    ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one⟩,
    ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩, Iff.rfl⟩

/-- Rows 12 and 15 are satisfiable without row 5: an addition that takes longer for a greater first operand, as hardware
    may for a text that names the timing of its operands open. -/
theorem catalogue_openTime_erfuellbar :
    ∃ h : Hw, h.PlatformOk ∧ (catalogue 12).holds h ∧ (catalogue 15).holds h ∧ ¬ (catalogue 5).holds h := by
  obtain ⟨h, _⟩ := Hw.PlatformOk_erfuellbar
  refine ⟨{ h with
      pageWords := 512, dur := fun i _ v => (match i with | .arith _ _ a _ => v.reg a | _ => 0) + 1,
      touch := fun _ _ _ => 0, dmaCoherent := true, iommuFlushOnRevoke := true, persistAtomic8 := true,
      specFollowsCode := true, rsbSafe := true, bhiSafe := true, storeBypass := false, bufferSampling := false,
      divStaleSafe := true },
    ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.succ_pos _⟩, ⟨⟨rfl, rfl, rfl⟩, rfl⟩,
    ⟨⟨rfl, rfl⟩, ?_, fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩, ?_⟩
  · intro i w v v' _ _ _ hr
    cases i with
    | arith o r a b => exact congrArg (· + 1) (hr a (List.mem_cons_self ..))
    | _ => rfl
  · intro h5
    have := h5.1 (.arith .add 0 0 0) 0 ⟨0, fun _ => 0, 0, []⟩ ⟨0, fun _ => 1, 0, []⟩
      (fun _ _ _ _ he => by cases he; exact ⟨(nomatch ·), (nomatch ·)⟩)
      (fun _ _ _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h)
      (fun _ _ _ h => nomatch h) (fun _ _ _ _ _ _ h => nomatch h) (fun _ _ h => nomatch h) rfl rfl rfl
    exact absurd (show (1 : Nat) = 2 from this) (by decide)

/-- A clock whose first reading is `s` and that shows one more for every `n` units of time, until it stands at the last
    word: what a host's clock is, whatever its first reading and its resolution. -/
def countingClock (s n : Nat) (tl : List (Nat × Nat)) : Nat := min (s + (tl.map Prod.snd).sum / n) (2 ^ 64 - 1)

/-- A bounded sum of a bounded sum is below the bounded sum of both. -/
theorem min_step {a b c m : Nat} (h : a + b ≤ c) : min (min a m + b) m ≤ min c m := by
  refine Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _) ?_, Nat.min_le_right _ _⟩
  exact Nat.le_trans (Nat.add_le_add_right (Nat.min_le_left _ _) _) h

/-- Row 28 (`monotonicClock`) holds of every such clock: for every resolution and whatever each start of the machine
    reads first below `2 ^ 63`, zero or not, more or less than the start before showed. -/
theorem countingClock_holds {h : Hw} {f : Nat → Nat} {n : Nat} (hs : ∀ s, f s < 2 ^ 63) (hn : 0 < n)
    (hc : h.clock = fun s => countingClock (f s) n) : (catalogue 28).holds h := by
  refine ⟨n, hn, fun s => ⟨?_, fun tl => ?_, fun tl ext => ?_⟩⟩
  · rw [hc]
    refine Nat.lt_of_le_of_lt (Nat.min_le_left _ _) ?_
    rw [List.map_nil, List.sum_nil, Nat.zero_div]
    exact hs s
  · rw [hc]
    exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (Nat.two_pow_pos 64) Nat.zero_lt_one)
  · rw [hc]
    show min (countingClock _ _ _ + _) _ ≤ countingClock _ _ _
    rw [countingClock, countingClock, List.map_append, List.sum_append]
    refine min_step ?_
    rw [Nat.add_assoc]
    refine Nat.add_le_add_left ((Nat.le_div_iff_mul_le hn).mpr ?_) _
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

/-- Row 28 is satisfiable with the platform premises, for every resolution and every first reading of each start. -/
theorem catalogue_monotonicClock_erfuellbar {f : Nat → Nat} {n : Nat} (hs : ∀ s, f s < 2 ^ 63) (hn : 0 < n) :
    ∃ h : Hw, h.PlatformOk ∧ (catalogue 28).holds h ∧ ∀ s, h.clock s [] = f s := by
  obtain ⟨h, hh⟩ := Hw.PlatformOk_erfuellbar
  refine ⟨{ h with clock := fun s => countingClock (f s) n }, hh, countingClock_holds hs hn rfl, fun s => ?_⟩
  show min (f s + 0 / n) (2 ^ 64 - 1) = f s
  rw [Nat.zero_div]
  exact Nat.min_eq_left (Nat.le_sub_one_of_lt (Nat.lt_trans (hs s) (Nat.pow_lt_pow_right (by decide) (by decide))))

/-- A clock of row 28 never stands still for good before its last word: from every reading below it, every later stretch
    that takes long enough moves it. A clock that shows one number for ever does not have the row. -/
theorem catalogue_monotonicClock_moves {h : Hw} (hr : (catalogue 28).holds h) : ∃ n, 0 < n ∧ ∀ s tl ext,
    h.clock s tl < 2 ^ 64 - 1 → n ≤ (ext.map Prod.snd).sum → h.clock s tl < h.clock s (tl ++ ext) := by
  obtain ⟨n, hn, h1⟩ := hr
  refine ⟨n, hn, fun s tl ext h2 h3 => Nat.lt_of_lt_of_le (Nat.lt_min.mpr ⟨?_, h2⟩) ((h1 s).2.2 tl ext)⟩
  exact Nat.lt_add_of_pos_right (Nat.div_pos h3 hn)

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

/-- Row 28 holds together with every row a text selects beside it: those of every text, of a text with a secret or a
    key, with a domain of its own time, with a budget, a session, a random answer or an outside party. -/
theorem catalogue_clock_erfuellbar {f : Nat → Nat} {n : Nat} (hs : ∀ s, f s < 2 ^ 63) (hn : 0 < n) :
    ∃ h : Hw, h.PlatformOk ∧ (∀ s, h.clock s [] = f s) ∧ ∀ i ∈ [28, 1, 2, 3, 36, 5, 37, 7, 8, 9, 10, 11, 12, 13, 14, 15,
      17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31], (catalogue i).holds h := by
  obtain ⟨h0, hh0⟩ := Hw.CryptoOk_erfuellbar
  refine ⟨{ h0 with
      pageWords := 512, dur := fun _ _ _ => 1, touch := fun _ _ _ => 0, clock := fun s => countingClock (f s) n,
      timingCell := fun d => d, outsideTouches := fun _ => false, isolated := fun _ => true,
      memPartitioned := fun _ => true, corePartitioned := fun _ => true, faults := false, storeBypass := false,
      fixedFreq := true, cpuFaults := false, crashes := false, mca := true, specBarrier := true, persistAtomic8 := true,
      specFollowsCode := true, rsbSafe := true, bhiSafe := true, dmaCoherent := true, bufferSampling := false,
      divStaleSafe := true, freshRandom := true, imageIntact := true, fair := true, fairBound := 1,
      authenticLink := true, iommuFlushOnRevoke := true, noSignals := true, noUndeclaredAccess := true,
      residentPrivate := true, noPhysicalObservation := true, noRestore := true, stableHw := true,
      noPartialReset := true, zeroesFresh := true },
    ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one⟩, fun s => ?_, List.forall_mem_cons.mpr
      ⟨countingClock_holds hs hn rfl, ?_⟩⟩
  · show min (f s + 0 / n) (2 ^ 64 - 1) = f s
    rw [Nat.zero_div]
    exact Nat.min_eq_left (Nat.le_sub_one_of_lt (Nat.lt_trans (hs s) (Nat.pow_lt_pow_right (by decide) (by decide))))
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨rfl, rfl, rfl⟩, ⟨fun _ h => h, rfl, rfl, rfl⟩, rfl, ⟨Nat.zero_lt_one, fun _ _ _ => Nat.le_mul_of_pos_right 1
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 _))⟩,
      ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟨rfl, rfl, rfl⟩, rfl⟩, rfl, ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
      ⟨⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩, rfl, rfl, ⟨rfl, Nat.zero_lt_one⟩, rfl,
      rfl, rfl, hh0, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Gabbro.Core.Ref
