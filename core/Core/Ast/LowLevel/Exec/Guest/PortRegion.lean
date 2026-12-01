module

public import Core.Ast.LowLevel.Exec.Guest.Meaning
public import Core.Ast.LowLevel.Meaning
public import Core.Katalog.Ziel
public import Core.Katalog.Geraet

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- Ports are a device region of the port address space, which a target row
    has or not. The x86-64 row has a port address space of width 16. -/
theorem portWidthX86 : AddressSpace.width Plattform.x86_64 .port = some 16 := rfl

/-- Rows without a port space have no port width. -/
theorem portWidthAarch64 : AddressSpace.width Plattform.aarch64 .port = none := rfl

/-- Rows without a port space have no port width. -/
theorem portWidthRiscv64 : AddressSpace.width Plattform.riscv64 .port = none := rfl

/-- The x86-64 UART is an io-port device region inside the port bound. The
    general device grant (`grantDevice` of a catalogue device whose bus is
    `ioPorts`, `assign device to vm` at the VM level) is the neutral
    replacement of the deleted port-range grant. -/
theorem uartIoX86 :
    (Plattform.x86_64.uart).bus = .ioPorts ∧
      (Plattform.x86_64.uart).window.bis ≤ 2 ^ 16 := by
  refine ⟨rfl, by simp only [Plattform.uart]; omega⟩

/-- A row without a port space refuses the port address space at elaboration:
    `address<port>` denotes nothing on it. This is the counterprogram to a
    port-region grant on such a row. -/
def PortRegionRefusalAussage : Prop :=
  ∀ (k : Katalog) (scope : RegionScope),
    k.plattform = Plattform.aarch64 →
    elaborate k scope (.addressType .port) = none

theorem portRegionRefusal : PortRegionRefusalAussage := by
  intro k scope hk
  have hnone : (AddressSpace.width k.plattform .port).isSome = false := by
    rw [hk]
    rfl
  simp only [elaborate, hnone, Bool.false_eq_true, dite_false]

/-- A device grant with no held guest and no present device is refused. -/
def PortRegionDeviceRefusalAussage : Prop :=
  ∃ policy frame guest device,
    evaluateGuestRight policy (.grantDevice device guest) frame = none

theorem portRegionDeviceRefusal : PortRegionDeviceRefusalAussage := by
  refine ⟨⟨[], [], []⟩, { guests := [], devices := [] }, 0, 0, ?_⟩
  rfl

/-- The neutral device-region grant is jointly satisfiable: an admitted
    general device grant, which on the x86-64 row covers io-port devices.
    No compiler run, only the model's own decision function. -/
def PortRegionErfuellbarAussage : Prop :=
  ∃ policy frame, (evaluateGuestRight policy (.grantDevice 0 0) frame).isSome

private def portPolicy : GuestRightPolicy :=
  ⟨[1], [0], [(0, 7)]⟩

private def portFrame : GuestRightFrame :=
  { guests := [0], devices := [0], buffers := [0, 1, 2], faultTargets := [7],
    iommuAttachments := [(7, 0)], guestMemoryBytes := 4096, rights := [],
    syscallEntries := [] }

theorem portRegionErfuellbar : PortRegionErfuellbarAussage := by
  refine ⟨portPolicy, portFrame, ?_⟩
  rfl

end Gabbro.Core.Ast.LowLevel
