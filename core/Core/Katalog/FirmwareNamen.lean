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
def DienstAbi.name (abi : DienstAbi) : String :=
  if _h0 : abi.aufrufForm = 0 then "bios_int"
  else if _h1 : abi.aufrufForm = 1 then "uefi_x64"
  else if _h2 : abi.aufrufForm = 2 then "uefi_aapcs"
  else if _h3 : abi.aufrufForm = 3 then "psci_smc"
  else if _h4 : abi.aufrufForm = 4 then "sbi_ecall"
  else String.ofList ("abi_".toList ++ List.replicate (100 + abi.aufrufForm) 'x')

theorem DienstAbi.name_injective : Function.Injective DienstAbi.name := by
  intro a b same
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  by_cases ha : a < 5
  · by_cases hb : b < 5
    · interval_cases a <;> interval_cases b <;>
        simp only [DienstAbi.name, eq_self_iff_true, dite_true, dite_false,
          String.reduceEq] at same ⊢ <;>
        first | rfl | exact same.elim
    · have hb0 : b ≠ 0 := by omega
      have hb1 : b ≠ 1 := by omega
      have hb2 : b ≠ 2 := by omega
      have hb3 : b ≠ 3 := by omega
      have hb4 : b ≠ 4 := by omega
      interval_cases a <;>
        simp only [DienstAbi.name, hb0, hb1, hb2, hb3, hb4, eq_self_iff_true,
          dite_true, dite_false] at same <;>
        have hlist := congrArg String.toList same <;>
        simp only [String.toList_ofList] at hlist <;>
        have hlen := congrArg List.length hlist <;>
        simp only [List.length_append, List.length_replicate] at hlen <;>
        have h4 : "abi_".toList.length = 4 := rfl <;>
        simp only [h4] at hlen <;>
        omega
  · have ha0 : a ≠ 0 := by omega
    have ha1 : a ≠ 1 := by omega
    have ha2 : a ≠ 2 := by omega
    have ha3 : a ≠ 3 := by omega
    have ha4 : a ≠ 4 := by omega
    by_cases hb : b < 5
    · interval_cases b <;>
        simp only [DienstAbi.name, ha0, ha1, ha2, ha3, ha4, eq_self_iff_true,
          dite_true, dite_false] at same <;>
        have hlist := congrArg String.toList same <;>
        simp only [String.toList_ofList] at hlist <;>
        have hlen := congrArg List.length hlist <;>
        simp only [List.length_append, List.length_replicate] at hlen <;>
        have h4 : "abi_".toList.length = 4 := rfl <;>
        simp only [h4] at hlen <;>
        omega
    · have hb0 : b ≠ 0 := by omega
      have hb1 : b ≠ 1 := by omega
      have hb2 : b ≠ 2 := by omega
      have hb3 : b ≠ 3 := by omega
      have hb4 : b ≠ 4 := by omega
      simp only [DienstAbi.name, ha0, ha1, ha2, ha3, ha4, hb0, hb1, hb2, hb3, hb4,
        eq_self_iff_true, dite_true, dite_false] at same
      have hlist := congrArg String.toList same
      simp only [String.toList_ofList] at hlist
      have hlen := congrArg List.length hlist
      simp only [List.length_append, List.length_replicate] at hlen
      have h4 : "abi_".toList.length = 4 := rfl
      simp only [h4] at hlen
      have hab : a = b := by omega
      cases hab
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
