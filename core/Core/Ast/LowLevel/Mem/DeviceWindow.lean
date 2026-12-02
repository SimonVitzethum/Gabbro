module

public import Core.Katalog.Auswahl
public import Core.Katalog.VirtUnit

@[expose] public section

namespace Gabbro.Core.Katalog

instance (z : ZielDaten) (extent : Strecke) : Decidable (extent.seiten z) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Device mappings require an approved target attribute. The catalogue has an
    ordered device attribute for the ARM target and an effective UC attribute
    for x86. Its base Sv39 row supplies no device page attribute. -/
def ZielDaten.deviceMappingKind (target : ZielDaten) : Bool :=
  target.page.geraeteAbbildung

/-- A named, selected MMIO row grants only complete pages inside its window.
    Widening a sub-page window would grant addresses outside the device row. -/
def Katalog.deviceWindow (k : Katalog) (endpoint : Endpunkt) : Option Strecke := do
  let row ← k.plattform.geraet endpoint
  if k.enthaelt (.endpoint endpoint) ∧ row.bus = .mmio ∧
      k.plattform.ziel.deviceMappingKind = true ∧
      row.window.seiten k.plattform.ziel then
    some row.window
  else none

/-- Meaning preservation per row: the x86 and AArch64 rows admit a device mapping,
    the RISC-V row refuses one, as the former paging rows decided. -/
theorem x86_deviceMappingKind : Plattform.x86_64.ziel.deviceMappingKind = true := rfl

theorem arm_deviceMappingKind : Plattform.aarch64.ziel.deviceMappingKind = true := rfl

theorem riscv_deviceMappingKind : Plattform.riscv64.ziel.deviceMappingKind = false := rfl

/-- The checker admits the write-combining mapping and the device mapping on the
    x86 row and refuses both on the RISC-V row, while the normal mapping stays
    admitted everywhere: the former page-table decisions, now over row data. -/
def SeitenAbbildungAussage : Prop :=
  Plattform.x86_64.ziel.ramMappingKind .writeCombining = true ∧
  Plattform.x86_64.ziel.ramMappingKind .normal = true ∧
  Plattform.x86_64.ziel.ramMappingKind .device = false ∧
  Plattform.riscv64.ziel.ramMappingKind .writeCombining = false ∧
  Plattform.riscv64.ziel.ramMappingKind .normal = true ∧
  Plattform.x86_64.ziel.deviceMappingKind = true ∧
  Plattform.riscv64.ziel.deviceMappingKind = false ∧
  Plattform.x86_64.ziel.vcpuWidth 16 = true ∧
  Plattform.riscv64.ziel.vcpuWidth 16 = false

theorem seitenAbbildung : SeitenAbbildungAussage := by
  simp only [SeitenAbbildungAussage, ZielDaten.ramMappingKind, ZielDaten.deviceMappingKind,
    ZielDaten.vcpuWidth, MemoryKind.properties, Plattform.ziel]
  decide

/-- The premises of the page-table description hold jointly on the x86 row: its
    wellformed target admits write-combining and refuses the device kind. -/
theorem seitenAbbildung_erfuellbar :
    ∃ z : ZielDaten,
      z.gut ∧ z.ramMappingKind .writeCombining = true ∧ z.ramMappingKind .device = false :=
  ⟨Plattform.x86_64.ziel, ziele_gut _, by decide, by decide⟩

theorem Katalog.deviceWindow_grant {k : Katalog} {endpoint : Endpunkt} {extent : Strecke}
    (found : k.deviceWindow endpoint = some extent) :
    ∃ row, k.plattform.geraet endpoint = some row ∧ k.enthaelt (.endpoint endpoint) ∧
      row.bus = .mmio ∧ k.plattform.ziel.deviceMappingKind = true ∧
      row.window.seiten k.plattform.ziel ∧ extent = row.window := by
  cases lookup : k.plattform.geraet endpoint with
  | none =>
    simp only [deviceWindow, lookup, Option.bind_eq_bind, Option.bind_none] at found
    cases found
  | some row =>
    simp only [deviceWindow, lookup, Option.bind_eq_bind, Option.bind_some] at found
    split at found
    · rename_i granted
      exact ⟨row, rfl, granted.1, granted.2.1, granted.2.2.1, granted.2.2.2,
        (Option.some.inj found).symm⟩
    · cases found

end Gabbro.Core.Katalog
