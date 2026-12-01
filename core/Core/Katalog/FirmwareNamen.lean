module

public import Core.Katalog.Auswahl

@[expose] public section

namespace Gabbro.Core.Katalog

/-- Surface row names for the pinned firmware interfaces. The endpoint owns the
    operation table, the ABI, and the commit and answer rules for every service. -/
inductive FirmwareZeile where
  | biosServices
  | uefi210
  | psci
  | sbi
  deriving DecidableEq, Repr

def FirmwareZeile.name : FirmwareZeile → String
  | .biosServices => "bios_services"
  | .uefi210 => "uefi_2_10"
  | .psci => "psci"
  | .sbi => "sbi"

def FirmwareZeile.endpunkt : FirmwareZeile → Endpunkt
  | .biosServices => .bios
  | .uefi210 => .uefi
  | .psci => .psci
  | .sbi => .sbi

def DienstAbi.name : DienstAbi → String
  | .biosInterrupt => "bios_int"
  | .efiX64 => "uefi_x64"
  | .efiAapcs => "uefi_aapcs"
  | .psciSmc => "psci_smc"
  | .sbiEcall => "sbi_ecall"

theorem DienstAbi.name_injective : Function.Injective DienstAbi.name := by
  intro a b same
  cases a <;> cases b <;> simp only [DienstAbi.name, String.reduceEq] at same ⊢

theorem FirmwareZeile.name_injective : Function.Injective FirmwareZeile.name := by
  intro a b same
  cases a <;> cases b <;> simp only [FirmwareZeile.name, String.reduceEq] at same ⊢

def FirmwareZeile.zugelassen (row : FirmwareZeile) (k : Katalog) (abi : DienstAbi) : Prop :=
  k.enthaelt (.endpoint row.endpunkt) ∧ k.plattform.firmwareAbi row.endpunkt = some abi

instance (row : FirmwareZeile) (k : Katalog) (abi : DienstAbi) :
    Decidable (row.zugelassen k abi) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The core-start mechanism of each row resolves: the x86 row signals directly,
    the AArch64 and RISC-V rows ask the firmware row their mechanism names, and
    both named rows are selected; no row carries an unknown name. -/
def KernstartAufgeloestAussage : Prop :=
  Plattform.x86_64.ziel.coreStart.mechanismus = .ipi ∧
  Plattform.aarch64.ziel.coreStart.mechanismus = .firmwareAnfrage "psci" 0xC4000003 ∧
  Plattform.riscv64.ziel.coreStart.mechanismus = .firmwareAnfrage "sbi" 0 ∧
  (∀ row : FirmwareZeile, row.name = "psci" →
    Plattform.aarch64.katalog.enthaelt (.endpoint row.endpunkt)) ∧
  (∀ row : FirmwareZeile, row.name = "sbi" →
    Plattform.riscv64.katalog.enthaelt (.endpoint row.endpunkt)) ∧
  ¬ ∃ row : FirmwareZeile, row.name = "tpm"

theorem kernstartAufgeloest : KernstartAufgeloestAussage := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro row h
    have eq : row = .psci :=
      FirmwareZeile.name_injective (show row.name = FirmwareZeile.psci.name from h)
    subst eq
    simp only [Plattform.katalog, Katalog.enthaelt, Plattform.zeilen, ZielZeilen,
      Plattform.endpunkte, Plattform.dauerZeilen, Plattform.zufallZeilen,
      FirmwareZeile.endpunkt, List.append_nil]
    apply List.mem_append_right
    apply List.mem_cons_of_mem
    apply List.mem_append_left
    apply List.mem_map_of_mem
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  · intro row h
    have eq : row = .sbi :=
      FirmwareZeile.name_injective (show row.name = FirmwareZeile.sbi.name from h)
    subst eq
    simp only [Plattform.katalog, Katalog.enthaelt, Plattform.zeilen, ZielZeilen,
      Plattform.endpunkte, Plattform.dauerZeilen, Plattform.zufallZeilen,
      FirmwareZeile.endpunkt, List.append_nil]
    apply List.mem_append_right
    apply List.mem_cons_of_mem
    apply List.mem_append_left
    apply List.mem_map_of_mem
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  · intro h
    obtain ⟨row, hr⟩ := h
    cases row <;> simp only [FirmwareZeile.name, String.reduceEq] at hr

/-- The premises of the resolved core start hold jointly: the AArch64 row asks
    the selected psci row. -/
theorem kernstartAufgeloest_erfuellbar :
    ∃ (p : Plattform) (row : FirmwareZeile),
      p.ziel.coreStart.mechanismus = .firmwareAnfrage row.name 0xC4000003 ∧
        p.katalog.enthaelt (.endpoint row.endpunkt) := by
  refine ⟨.aarch64, .psci, rfl, ?_⟩
  simp only [Plattform.katalog, Katalog.enthaelt, Plattform.zeilen, ZielZeilen,
    Plattform.endpunkte, Plattform.dauerZeilen, Plattform.zufallZeilen,
    FirmwareZeile.endpunkt, List.append_nil]
  apply List.mem_append_right
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  apply List.mem_map_of_mem
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))

end Gabbro.Core.Katalog
