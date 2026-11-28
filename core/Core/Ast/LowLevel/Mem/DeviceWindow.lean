module

public import Core.Katalog.Auswahl

@[expose] public section

namespace Gabbro.Core.Katalog

instance (z : ZielDaten) (extent : Strecke) : Decidable (extent.seiten z) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Device mappings require an approved target attribute. The catalogue has an
    ordered device attribute for the ARM target and an effective UC attribute
    for x86. Its base Sv39 row supplies no device page attribute. -/
def ZielDaten.deviceMappingKind (target : ZielDaten) : Bool :=
  match target.page with
  | .x86FourLevel | .arm4KiB48 => true
  | .sv39 => false

/-- A named, selected MMIO row grants only complete pages inside its window.
    Widening a sub-page window would grant addresses outside the device row. -/
def Katalog.deviceWindow (k : Katalog) (endpoint : Endpunkt) : Option Strecke := do
  let row ← k.plattform.geraet endpoint
  if k.enthaelt (.endpoint endpoint) ∧ row.bus = .mmio ∧
      k.plattform.ziel.deviceMappingKind = true ∧
      row.window.seiten k.plattform.ziel then
    some row.window
  else none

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
