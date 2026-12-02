module

import Mathlib.Tactic.IntervalCases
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
  | .biosServices => .firmware "bios"
  | .uefi210 => .firmware "uefi"
  | .psci => .firmware "psci"
  | .sbi => .firmware "sbi"

theorem FirmwareZeile.name_injective : Function.Injective FirmwareZeile.name := by
  intro a b same
  cases a <;> cases b <;> simp only [FirmwareZeile.name, String.reduceEq] at same ⊢

/-- Neutral ABI description: the surface name the declaration spells and the trap form
    the caller uses. The name is the name of the ABI description of the selected row;
    the elaboration resolves it against the row data (`firmwareAbi`), an unknown name
    is refused. A new architecture is a new row of this data, never a new constructor;
    the former ABI names remain as the known row names. -/
def DienstAbi.name : DienstAbi → String
  | ⟨0⟩ => "bios_int"
  | ⟨1⟩ => "uefi_x64"
  | ⟨2⟩ => "uefi_aapcs"
  | ⟨3⟩ => "psci_smc"
  | ⟨4⟩ => "sbi_ecall"
  | ⟨n + 5⟩ => String.ofList ("abi_".toList ++ List.replicate (100 + n) 'x')

theorem DienstAbi.name_injective : Function.Injective DienstAbi.name := by
  intro a b same
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  by_cases ha : a < 5
  · by_cases hb : b < 5
    · interval_cases a <;> interval_cases b <;>
        simp only [DienstAbi.name, String.reduceEq] at same ⊢ <;>
        first | rfl | exact same.elim
    · have hb5 : 5 ≤ b := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb5
      have heq : 5 + m = m + 5 := Nat.add_comm 5 m
      rw [heq] at same ⊢
      interval_cases a <;>
        simp only [DienstAbi.name] at same <;>
        have hlist := congrArg String.toList same <;>
        simp only [String.toList_ofList] at hlist <;>
        have hlen := congrArg List.length hlist <;>
        simp only [List.length_append, List.length_replicate] at hlen <;>
        have h4 : "abi_".toList.length = 4 := rfl <;>
        simp only [h4] at hlen <;>
        have hbios : "bios_int".toList.length = 8 := rfl <;>
        have huefiX : "uefi_x64".toList.length = 8 := rfl <;>
        have huefiA : "uefi_aapcs".toList.length = 10 := rfl <;>
        have hpsci : "psci_smc".toList.length = 8 := rfl <;>
        have hsbi : "sbi_ecall".toList.length = 9 := rfl <;>
        omega
  · have ha5 : 5 ≤ a := by omega
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ha5
    have heqA : 5 + n = n + 5 := Nat.add_comm 5 n
    rw [heqA] at same ⊢
    by_cases hb : b < 5
    · interval_cases b <;>
        simp only [DienstAbi.name] at same <;>
        have hlist := congrArg String.toList same <;>
        simp only [String.toList_ofList] at hlist <;>
        have hlen := congrArg List.length hlist <;>
        simp only [List.length_append, List.length_replicate] at hlen <;>
        have h4 : "abi_".toList.length = 4 := rfl <;>
        simp only [h4] at hlen <;>
        have hbios : "bios_int".toList.length = 8 := rfl <;>
        have huefiX : "uefi_x64".toList.length = 8 := rfl <;>
        have huefiA : "uefi_aapcs".toList.length = 10 := rfl <;>
        have hpsci : "psci_smc".toList.length = 8 := rfl <;>
        have hsbi : "sbi_ecall".toList.length = 9 := rfl <;>
        omega
    · have hb5 : 5 ≤ b := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb5
      have heqB : 5 + m = m + 5 := Nat.add_comm 5 m
      rw [heqB] at same ⊢
      simp only [DienstAbi.name] at same
      have hlist := congrArg String.toList same
      simp only [String.toList_ofList] at hlist
      have hlen := congrArg List.length hlist
      simp only [List.length_append, List.length_replicate] at hlen
      have h4 : "abi_".toList.length = 4 := rfl
      simp only [h4] at hlen
      have hmn : n = m := by omega
      cases hmn
      rfl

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
