module

public import Core.Trusted.Platform.Hardware
public import Core.Trusted.Proofs.Platform.Hardware

/-
  The platforms of the catalogue (PERFECT-MODEL §3.3, step M2): the named target configurations
  x86-64, AArch64 and RISC-V 64. A platform row states, beyond `Hw.PlatformOk` (which every
  platform requires), the architecture guarantees of the platform and the granule of the named
  configuration, as one named `Row`. A program never writes a platform row; it selects the
  platform, and selecting the platform row is a duty of the future checker `M₀`: today
  `rowsOfText` selects catalogue rows by Nat index and `CodeModel.rowsHold` ranges over the
  catalogue only, so no platform row is selected or assumed by the goal yet (the same open
  checker duty as `rowsHold` itself, PERFECT-MODEL §8 step M1). Claimed here are exactly the
  architecture guarantees: multi-copy atomicity on x86-64 (TSO, for WB normal memory) and on
  AArch64 (for Normal memory) — read exactly as the catalogue row `multiCopyAtomic` reads it,
  since `Hw` distinguishes no access type — and on RISC-V neither multi-copy atomicity (base
  RVWMO is not multi-copy atomic; its TSO is an optional extension) nor a speculation barrier
  (there is no architectural one; no out-of-order RISC-V core has one), so the RISC-V row
  claims no memory-order fact. A speculation barrier is a mitigation fact, not an architecture
  guarantee (a serialising `lfence` on x86-64, `dsb sy; isb` with FEAT_SB on AArch64), so it
  stays an individual catalogue row a program selects, never a platform fact. The 4 KiB
  granule (512 words) is a fact of the named configuration, not of the architecture (16 KiB
  and 64 KiB AArch64 granules exist), and is named as such. Microarchitectural facts a
  configuration may or may not have stay free. The joint satisfiability of each platform row
  with `PlatformOk` is proved below, one witness per platform.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A target platform of the catalogue: a named configuration of an architecture. -/
inductive Platform where
  | x86_64
  | aarch64
  | riscv64
  deriving DecidableEq, Repr

/-- The name a platform is selected by (the future checker's duty, see the header). -/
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

/-- Every platform's name selects the platform. -/
theorem Platform.ofName_name (p : Platform) : Platform.ofName p.name = some p := by
  cases p <;> rfl

/-- What the platform guarantees of a hardware choice, beyond `Hw.PlatformOk`: multi-copy
    atomicity on x86-64 and AArch64 (read as the catalogue row `multiCopyAtomic` reads it: `Hw`
    distinguishes no access type, and the guarantee is for WB normal memory on x86-64 and for
    Normal memory on AArch64), and on every platform the 4 KiB granule of the named
    configuration. On RISC-V no memory-order fact is claimed. A speculation barrier is not
    claimed on any platform: it is a mitigation fact, selected as the individual catalogue
    row `speculationBarrier`. -/
def Platform.supports (p : Platform) (h : Hw) : Prop :=
  match p with
  | .x86_64 => h.mca = true ∧ h.pageWords = 512
  | .aarch64 => h.mca = true ∧ h.pageWords = 512
  | .riscv64 => h.pageWords = 512

/-- The platform as a named row of the catalogue (not yet selected by any text or leg; see the header). -/
def Platform.row (p : Platform) : Row :=
  ⟨"platform-" ++ p.name, p.supports⟩

/-- Every platform row holds jointly with the platform premise bundle: the `CryptoOk` witness
    at the platform's granule, on x86-64 and AArch64 with multi-copy atomicity, unit durations
    and the summed timeline as its clock (the `CryptoOk` witness under the
    `Hw.PlatformOk_erfuellbar` construction, with the platform fields set). -/
theorem Platform.satisfiable (p : Platform) : ∃ h : Hw, h.PlatformOk ∧ p.supports h := by
  obtain ⟨h, hh⟩ := Hw.CryptoOk_erfuellbar
  cases p with
  | x86_64 =>
      refine ⟨{ h with pageWords := 512, dur := fun _ _ _ => 1,
          wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, dmaCoherent := true,
          iommuFlushOnRevoke := true, persistAtomic8 := true, mca := true },
        ⟨hh, ⟨9, by omega, rfl⟩, fun _ _ _ => Nat.zero_lt_one, rfl, ?_, rfl, rfl, rfl⟩,
        rfl, rfl⟩
      intro tl x
      show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
      rw [List.foldl_append]
      exact Nat.le_refl _
  | aarch64 =>
      refine ⟨{ h with pageWords := 512, dur := fun _ _ _ => 1,
          wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, dmaCoherent := true,
          iommuFlushOnRevoke := true, persistAtomic8 := true, mca := true },
        ⟨hh, ⟨9, by omega, rfl⟩, fun _ _ _ => Nat.zero_lt_one, rfl, ?_, rfl, rfl, rfl⟩,
        rfl, rfl⟩
      intro tl x
      show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
      rw [List.foldl_append]
      exact Nat.le_refl _
  | riscv64 =>
      refine ⟨{ h with pageWords := 512, dur := fun _ _ _ => 1,
          wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, dmaCoherent := true,
          iommuFlushOnRevoke := true, persistAtomic8 := true },
        ⟨hh, ⟨9, by omega, rfl⟩, fun _ _ _ => Nat.zero_lt_one, rfl, ?_, rfl, rfl, rfl⟩,
        rfl⟩
      intro tl x
      show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
      rw [List.foldl_append]
      exact Nat.le_refl _

/-- Every name selects at most its own platform: a name that selects `p` is `p`'s name. -/
theorem Platform.name_ofName {s : String} {p : Platform}
    (h : Platform.ofName s = some p) : s = p.name := by
  by_cases h1 : s = "x86_64"
  · subst h1
    cases p with
    | x86_64 => rfl
    | aarch64 =>
        simp only [Platform.ofName] at h
        cases h
    | riscv64 =>
        simp only [Platform.ofName] at h
        cases h
  · by_cases h2 : s = "aarch64"
    · subst h2
      cases p with
      | x86_64 =>
          simp only [Platform.ofName] at h
          cases h
      | aarch64 => rfl
      | riscv64 =>
          simp only [Platform.ofName] at h
          cases h
    · by_cases h3 : s = "riscv64"
      · subst h3
        cases p with
        | x86_64 =>
            simp only [Platform.ofName] at h
            cases h
        | aarch64 =>
            simp only [Platform.ofName] at h
            cases h
        | riscv64 => rfl
      · have hnone : Platform.ofName s = none := by
          simp only [Platform.ofName, h1, h2, h3]
        rw [hnone] at h
        cases h

/-- The row of a platform holds exactly what the platform supports. -/
theorem Platform.row_holds (p : Platform) (h : Hw) :
    (Platform.row p).holds h ↔ p.supports h :=
  Iff.rfl

end Gabbro.Core.Ref
