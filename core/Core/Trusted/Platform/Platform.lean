module

public import Core.Trusted.Platform.Hardware

/-
  The platforms of the catalogue (PERFECT-MODEL §3.3, step M2): the named target configurations
  x86-64, AArch64 and RISC-V 64. A platform row states what the architecture guarantees of a
  hardware choice `Hw` beyond `Hw.PlatformOk` (which every platform requires), as one named
  `Row` a program or a checker duty selects by the platform's name; a program never writes a
  platform row, it selects the platform. Only facts the architecture itself guarantees are
  claimed: for x86-64 the multi-copy atomicity of WB normal memory (TSO) and a fence that is a
  speculation barrier where the configuration serialises it (`lfence` with the dispatch-
  serialising bit set); for AArch64 the multi-copy atomicity of Normal memory and a fence that
  is a speculation barrier in the FEAT_SB configuration (`dsb sy; isb`); for RISC-V no
  multi-copy atomicity (base RVWMO is not multi-copy atomic; its TSO is an optional extension)
  and no architectural speculation barrier (no out-of-order RISC-V core has one), so the RISC-V
  row claims only the granule. Every platform row names the 4 KiB granule (512 words) of the
  configuration. Microarchitectural facts a configuration may or may not have (a speculation
  barrier on a given RISC-V core, a 16 KiB or 64 KiB AArch64 granule) stay free: a platform row
  that left them claimed would exclude hardware the architecture allows, and one that denied
  them would exclude hardware the architecture also allows. The joint satisfiability of each
  platform row with `PlatformOk` is proved below, one witness per platform.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A target platform of the catalogue: a named configuration of an architecture. -/
inductive Platform where
  | x86_64
  | aarch64
  | riscv64
  deriving DecidableEq, Repr

/-- The name a program or a checker duty selects a platform by. -/
def Platform.name : Platform → String
  | .x86_64 => "x86_64"
  | .aarch64 => "aarch64"
  | .riscv64 => "riscv64"

/-- The platform a name selects, if it names one. -/
def Platform.ofName : String → Option Platform
  | "x86_64" => some .x86_64
  | "aarch64" => some .aarch64
  | "riscv64" => some .riscv64
  | _ => none

/-- What the platform guarantees of a hardware choice, beyond `Hw.PlatformOk`: the 4 KiB
    granule of the configuration on every platform; multi-copy atomicity and a speculation
    barrier with every fence on x86-64 (serialising `lfence`) and on AArch64 (FEAT_SB); on
    RISC-V neither is guaranteed, so neither is claimed. -/
def Platform.supports (p : Platform) (h : Hw) : Prop :=
  match p with
  | .x86_64 => h.mca = true ∧ h.specBarrier = true ∧ h.pageWords = 512
  | .aarch64 => h.mca = true ∧ h.specBarrier = true ∧ h.pageWords = 512
  | .riscv64 => h.pageWords = 512

/-- The platform as a named row of the catalogue. -/
def Platform.row (p : Platform) : Row :=
  ⟨"platform-" ++ p.name, p.supports⟩

/-- Every platform row holds jointly with the platform premise bundle: the `CryptoOk` witness
    at the platform's granule, on x86-64 and AArch64 with multi-copy atomicity and a realised
    speculation barrier, unit durations and the summed timeline as its clock (the witness of
    `Hw.PlatformOk_erfuellbar`, with the platform fields set). -/
theorem Platform.satisfiable (p : Platform) : ∃ h : Hw, h.PlatformOk ∧ p.supports h := by
  obtain ⟨h, hh⟩ := Hw.CryptoOk_erfuellbar
  cases p with
  | x86_64 =>
      refine ⟨{ h with pageWords := 512, dur := fun _ _ _ => 1,
        wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, dmaCoherent := true,
        iommuFlushOnRevoke := true, persistAtomic8 := true, mca := true,
        specBarrier := true }, hh, ⟨9, rfl⟩, fun _ _ _ => Nat.zero_lt_one, rfl, ?_, rfl, rfl,
        rfl, rfl, rfl, rfl⟩
      intro tl x
      show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
      rw [List.foldl_append]
      exact Nat.le_refl _
  | aarch64 =>
      refine ⟨{ h with pageWords := 512, dur := fun _ _ _ => 1,
        wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, dmaCoherent := true,
        iommuFlushOnRevoke := true, persistAtomic8 := true, mca := true,
        specBarrier := true }, hh, ⟨9, rfl⟩, fun _ _ _ => Nat.zero_lt_one, rfl, ?_, rfl, rfl,
        rfl, rfl, rfl, rfl⟩
      intro tl x
      show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
      rw [List.foldl_append]
      exact Nat.le_refl _
  | riscv64 =>
      refine ⟨{ h with pageWords := 512, dur := fun _ _ _ => 1,
        wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, dmaCoherent := true,
        iommuFlushOnRevoke := true, persistAtomic8 := true }, hh, ⟨9, rfl⟩,
        fun _ _ _ => Nat.zero_lt_one, rfl, ?_, rfl, rfl, rfl, rfl⟩
      intro tl x
      show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
      rw [List.foldl_append]
      exact Nat.le_refl _

end Gabbro.Core.Ref
