module

public import Core.Trusted.Platform.Hardware

@[expose] public section

namespace Gabbro.Core.Ref

/-- The cryptographic premise bundle holds jointly: pairing as hash and key store (a key's number read as
    the triple of its two unpaired parts), with the keyed hash `pair (a ^^^ d) (b ^^^ (c * d))` of the
    triple `(a, b, c)` the key number decodes to, satisfies every clause of `CryptoOk`. -/
theorem Hw.CryptoOk_erfuellbar : ∃ h : Hw, h.CryptoOk := by
  have hunpair2 : ∀ b g : Nat, ∃ a0 b0 c0, Nat.pair b g = Nat.pair a0 (Nat.pair b0 c0) := by
    intro b g
    exact ⟨(Nat.unpair (Nat.pair b g)).1, (Nat.unpair (Nat.unpair (Nat.pair b g)).2).1,
      (Nat.unpair (Nat.unpair (Nat.pair b g)).2).2, by simp only [Nat.pair_unpair]⟩
  refine ⟨{ dur := fun _ _ _ => 0, timingCell := fun _ => 0, touch := fun _ _ _ => 0, wall := fun _ => 0,
            isolated := fun _ => false, hash := Nat.pair, confined := fun _ => false, faults := false,
            cpuFaults := false, crashes := false, mca := false, outsideTouches := fun _ => true,
            specBarrier := false,
            mac := fun k d => Nat.pair ((Nat.unpair k).1 ^^^ d)
              (((Nat.unpair (Nat.unpair k).2).1) ^^^ (((Nat.unpair (Nat.unpair k).2).2) * d)),
            keyOf := Nat.pair }, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- perfect secrecy: reach the target output at `d₁` under a key whose third component is `0`
    intro d₁ d₂ b g
    obtain ⟨a0, b0, c0, hK0⟩ := hunpair2 b g
    refine ⟨(Nat.unpair (Nat.pair (a0 ^^^ d₂ ^^^ d₁) (Nat.pair (b0 ^^^ (c0 * d₂)) 0))).1,
      (Nat.unpair (Nat.pair (a0 ^^^ d₂ ^^^ d₁) (Nat.pair (b0 ^^^ (c0 * d₂)) 0))).2, ?_⟩
    dsimp only
    rw [Nat.pair_unpair, hK0]
    simp only [Nat.unpair_pair, Nat.pair_eq_pair]
    constructor
    · simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.one_mul, Nat.zero_mul]
    · simp only [Nat.zero_mul, Nat.xor_zero]
  · intro a b a' b' h
    have h2 : Nat.pair a b = Nat.pair a' b' := h
    exact Nat.pair_eq_pair.mp h2
  · intro b g d d' h
    have hpair : Nat.pair ((Nat.unpair (Nat.pair b g)).1 ^^^ d) (((Nat.unpair (Nat.unpair (Nat.pair b g)).2).1) ^^^ (((Nat.unpair (Nat.unpair (Nat.pair b g)).2).2) * d))
        = Nat.pair ((Nat.unpair (Nat.pair b g)).1 ^^^ d') (((Nat.unpair (Nat.unpair (Nat.pair b g)).2).1) ^^^ (((Nat.unpair (Nat.unpair (Nat.pair b g)).2).2) * d')) := h
    have h1 : ((Nat.unpair (Nat.pair b g)).1) ^^^ d = ((Nat.unpair (Nat.pair b g)).1) ^^^ d' :=
      (Nat.pair_eq_pair.mp hpair).1
    have key : ∀ x : Nat, ((Nat.unpair (Nat.pair b g)).1) ^^^ (((Nat.unpair (Nat.pair b g)).1) ^^^ x) = x := by
      intro x
      simp only [← Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor, Nat.one_mul, Nat.zero_mul]
    calc d = ((Nat.unpair (Nat.pair b g)).1) ^^^ (((Nat.unpair (Nat.pair b g)).1) ^^^ d) := (key d).symm
      _ = ((Nat.unpair (Nat.pair b g)).1) ^^^ (((Nat.unpair (Nat.pair b g)).1) ^^^ d') := by rw [h1]
      _ = d' := key d'
  · intro b g d
    obtain ⟨a0, b0, c0, hK0⟩ := hunpair2 b g
    by_cases hc0 : c0 = 0
    · refine ⟨(Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).1,
        (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).2, ?_, ?_⟩
      · dsimp only
        rw [Nat.pair_unpair, hK0]
        intro hEq
        have h4 := (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp hEq).2).2
        rw [hc0] at h4
        exact absurd h4 (by decide)
      · dsimp only
        rw [Nat.pair_unpair, hK0]
        simp only [Nat.unpair_pair, Nat.pair_eq_pair]
        constructor
        · trivial
        · rw [hc0]; simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.one_mul, Nat.zero_mul]
    · refine ⟨(Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).1,
        (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).2, ?_, ?_⟩
      · dsimp only
        rw [Nat.pair_unpair, hK0]
        intro hEq
        have h4 := (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp hEq).2).2
        exact hc0 h4.symm
      · dsimp only
        rw [Nat.pair_unpair, hK0]
        simp only [Nat.unpair_pair, Nat.pair_eq_pair]
        constructor
        · trivial
        · simp only [Nat.zero_mul, Nat.xor_zero]
  · intro b g b' g' h
    have h2 : Nat.pair b g = Nat.pair b' g' := h
    exact Nat.pair_eq_pair.mp h2
  · intro b g d d' hd
    obtain ⟨a0, b0, c0, hK0⟩ := hunpair2 b g
    by_cases hc0 : c0 = 0
    · refine ⟨(Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).1,
        (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).2, ?_, ?_⟩
      · dsimp only
        rw [Nat.pair_unpair, hK0]
        simp only [Nat.unpair_pair, Nat.pair_eq_pair]
        constructor
        · trivial
        · rw [hc0]; simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.one_mul, Nat.zero_mul]
      · dsimp only
        rw [Nat.pair_unpair, hK0]
        intro hEq
        have hsnd := (Nat.pair_eq_pair.mp hEq).2
        rw [hc0] at hsnd
        simp only [Nat.unpair_pair] at hsnd
        have h0 : d ^^^ d' = 0 := by
          have htmp := congrArg (fun t => b0 ^^^ t) hsnd
          simp only [← Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor, Nat.one_mul, Nat.zero_mul] at htmp
          exact htmp
        apply hd
        calc d = (d ^^^ d') ^^^ d' := by simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.one_mul, Nat.zero_mul]
          _ = d' := by rw [h0]; simp only [Nat.zero_xor]
    · refine ⟨(Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).1,
        (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).2, ?_, ?_⟩
      · dsimp only
        rw [Nat.pair_unpair, hK0]
        simp only [Nat.unpair_pair, Nat.pair_eq_pair]
        constructor
        · trivial
        · simp only [Nat.zero_mul, Nat.xor_zero]
      · dsimp only
        rw [Nat.pair_unpair, hK0]
        intro hEq
        have hsnd := (Nat.pair_eq_pair.mp hEq).2
        simp only [Nat.unpair_pair] at hsnd
        apply hd
        have htmp := congrArg (fun t => b0 ^^^ t) hsnd
        simp only [← Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor, Nat.one_mul, Nat.zero_mul] at htmp
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hc0) htmp

/-- The platform premise bundle holds jointly: the `CryptoOk` witness at a 512-word page, unit durations
    and the summed timeline as its clock. -/
theorem Hw.PlatformOk_erfuellbar : ∃ h : Hw, h.PlatformOk := by
  obtain ⟨h, hh⟩ := Hw.CryptoOk_erfuellbar
  refine ⟨{ h with pageWords := 512, dur := fun _ _ _ => 1, wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, dmaCoherent := true, iommuFlushOnRevoke := true, persistAtomic8 := true }, hh, ⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one, rfl, ?_, rfl, rfl, rfl⟩
  intro tl x
  show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
  rw [List.foldl_append]
  exact Nat.le_refl _

/-- The page-bound row is satisfiable together with the platform premises: the platform witness has 512-word pages,
    so it satisfies the bound `2 ^ 9` (row `32 * 9 + 16`), and no bound below its page size. -/
theorem catalogue_pageBound_erfuellbar :
    ∃ h : Hw, h.PlatformOk ∧ (catalogue (32 * 9 + 16)).holds h ∧ ¬ (catalogue (32 * 8 + 16)).holds h := by
  obtain ⟨h, hh⟩ := Hw.CryptoOk_erfuellbar
  refine ⟨{ h with pageWords := 512, dur := fun _ _ _ => 1, wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, dmaCoherent := true, iommuFlushOnRevoke := true, persistAtomic8 := true },
    ⟨hh, ⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one, rfl, ?_, rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro tl x
    show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
    rw [List.foldl_append]
    exact Nat.le_refl _
  · show (512 : Nat) ≤ 2 ^ 9
    omega
  · show ¬ (512 : Nat) ≤ 2 ^ 8
    omega

end Gabbro.Core.Ref
