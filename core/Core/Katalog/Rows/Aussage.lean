module

public import Core.Katalog.Rows.Form
public import Core.Katalog.Geraet

@[expose] public section

namespace Gabbro.Core.Katalog

/-- Accelerator capabilities of a device come only from its row. This is a row
    lookup predicate, not a guarantee: it grants nothing by itself. -/
def GeraeteDaten.accelCapability (d : GeraeteDaten) (c : AccelCapability) : Prop :=
  ∃ row, d.accelerator = some row ∧ row.capability c

/-- A device without an accelerator row has no accelerator capability. No
    hardware property is excluded: a row may name any subset of capabilities,
    and a device with a row grants exactly what that row names. -/
def AcceleratorOhneZeileAussage : Prop :=
  ∀ (d : GeraeteDaten) (c : AccelCapability), d.accelerator = none →
    ¬ GeraeteDaten.accelCapability d c

theorem acceleratorOhneZeile : AcceleratorOhneZeileAussage := by
  intro d c hnone hcap
  obtain ⟨row, hrow, _⟩ := hcap
  rw [hnone] at hrow
  cases hrow

end Gabbro.Core.Katalog
