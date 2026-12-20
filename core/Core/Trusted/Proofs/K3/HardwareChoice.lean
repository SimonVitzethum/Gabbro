module

public import Core.Trusted.Proofs.K3.Model
public import Core.Trusted.Proofs.Platform.Hardware

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Joint witnesses for the rows of `p0` on A and on S: a fault-free hardware choice whose
    platform duties hold, and an S hardware with return addresses `i % 2 ^ 32` over the
    image of `p0`. -/
theorem p0_witnesses : ∃ h hw, M0.rowsHold p0 h ∧ M0.hwOkS p0 hw ∧
    h.faults = false ∧ h.cpuFaults = false ∧ hw.pageBytes = 4096 ∧
    hw.bufLimit = some 0 ∧ (∀ i ∈ M0.rowsOfS p0, i % 32 ≠ 5 ∧ i % 32 ≠ 10 ∧
      i % 32 ≠ 15 ∧ i % 32 ≠ 12) := by
  obtain ⟨h0, hh0⟩ := Hw.CryptoOk_erfuellbar
  set h : Hw := { h0 with
    pageWords := 512, dur := fun _ _ _ => 1, touch := fun _ _ _ => 0,
    wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, storeBypass := false,
    bufferSampling := false, specBarrier := true, specFollowsCode := true, cpuFaults := false,
    faults := false, crashes := false, dmaCoherent := true, iommuFlushOnRevoke := true,
    persistAtomic8 := true, blindHost := false, specWindow := 0, imageIntact := true,
    fair := true, fairBound := 1, noUndeclaredAccess := true,
    residentPrivate := true, noPhysicalObservation := true, noRestore := true } with hhdef
  set hw : S.SHw := { S.shwZero with
    hash := h.hash, mac := h.mac, keyOf := h.keyOf,
    retAddr := fun i => i % 2 ^ 32, doit := true, fixedFreq := true, valPrefetch := false,
    specBarrier := true, specFollowsCode := true, sampling := false, bufLimit := some 0,
    pageBytes := 4096, confined := fun _ => false, imageIntact := true } with hwdef
  have hplat : h.PlatformOk := by
    refine ⟨hh0, ⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one, rfl, ?_⟩
    intro tl x
    show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
    rw [List.foldl_append]
    exact Nat.le_refl _
  have hcodeN : ∀ a, 8 ≤ a → (M0.simage p0).code a = none := by
    intro a ha
    have hnone : (srules0.code p0)[a]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [srules0_code_p0_length]; omega)
    show (((srules0.code p0)[a]?).map Prod.fst) = none
    rw [hnone]
    rfl
  have hblindEq : h.blindHost =
      ((S.osCatalogue (osOfText p0)).map fun c => c.io.blind).getD false := by
    rw [p0_blind_false]
  refine ⟨h, hw, ⟨?_, hplat, hblindEq⟩, ⟨h, ?_, hplat, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_,
    ?_, ?_, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl, (fun _ => rfl),
    (fun _ => rfl), ?_, (fun _ => rfl), (fun _ => rfl), (fun _ => rfl), (fun _ => rfl), ⟨0, rfl⟩, ?_, rfl⟩, rfl, rfl, rfl, rfl, ?_⟩
  · intro i hi
    rw [p0_rowsOf] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show h.cpuFaults = false
      rfl
    · show h.faults = false
      rfl
    · show h.imageIntact = true
      rfl
    · exact ⟨rfl, Nat.zero_lt_one⟩
    · rfl
    · rfl
    · rfl
    · rfl
  · intro i hi
    rw [p0_rowsOfS] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show h.cpuFaults = false
      rfl
    · show h.faults = false
      rfl
    · show h.imageIntact = true
      rfl
    · exact ⟨rfl, Nat.zero_lt_one⟩
    · rfl
    · rfl
    · rfl
    · rfl
  · intro hc
    change (false = true) at hc
    cases hc
  · intro hc
    change (false = true) at hc
    cases hc
  · intro hc
    change (false = true) at hc
    cases hc
  · intro i
    show i % 2 ^ 32 < 2 ^ 32
    exact Nat.mod_lt i (by omega)
  · intro i j hi hj hij
    have hi8 : i < 8 := by
      by_contra hge
      have hge8 : 8 ≤ i := by omega
      rw [hcodeN i hge8] at hi
      cases hi
    have hj8 : j < 8 := by
      by_contra hge
      have hge8 : 8 ≤ j := by omega
      rw [hcodeN j hge8] at hj
      cases hj
    show i % 2 ^ 32 < j % 2 ^ 32
    rw [Nat.mod_eq_of_lt (show i < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show j < 2 ^ 32 by omega)]
    omega
  · intro hcon
    obtain ⟨i, hi, hm⟩ := hcon
    rw [p0_rowsOfS] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro c
    constructor
    · intro hc
      change (false = true) at hc
      cases hc
    · intro hc
      obtain ⟨i, hi, hm, -⟩ := hc
      rw [p0_rowsOfS] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      exfalso
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro i hi
    rw [p0_rowsOfS] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega⟩

/-- Some hardware choice satisfies the selected rows of `p0`. -/
theorem p0_rowsHold_witness : ∃ h, M0.rowsHold p0 h := by
  obtain ⟨h, -, hh, -, -, -, -, -, -⟩ := p0_witnesses
  exact ⟨h, hh⟩

/-- Some hardware of S satisfies the selected rows of `p0`. -/
theorem p0_hwOkS_witness : ∃ hw, M0.hwOkS p0 hw := by
  obtain ⟨-, hw, -, hh, -, -, -, -, -⟩ := p0_witnesses
  exact ⟨hw, hh⟩

end Gabbro.Core.Goal
