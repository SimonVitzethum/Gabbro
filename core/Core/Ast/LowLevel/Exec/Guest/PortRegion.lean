module

public import Core.Ast.LowLevel.Exec.Guest.Meaning
public import Core.Ast.LowLevel.Meaning
public import Core.Katalog.Ziel
public import Core.Katalog.Geraet

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- The neutral port-region bound: the width of the port address space of the
    row that has one. `grantPorts` is mapped onto the general device-region
    grant (`grantDevice` of a catalogue device whose bus is `ioPorts`, and
    `assign device to vm` at the VM level); the range check below is already
    the row's port-space bound, not an x86 number. -/
def portRegionLimit : Nat := 2 ^ 16

/-- The bound is the x86-64 row's port address width. -/
theorem portRegionLimit_row :
    portRegionLimit = 2 ^ (AddressSpace.width Plattform.x86_64 .port).getD 0 := rfl

/-- The x86-64 row has a port address space of width 16. -/
theorem portWidthX86 : AddressSpace.width Plattform.x86_64 .port = some 16 := rfl

/-- Rows without a port space have no port width. -/
theorem portWidthAarch64 : AddressSpace.width Plattform.aarch64 .port = none := rfl

/-- Rows without a port space have no port width. -/
theorem portWidthRiscv64 : AddressSpace.width Plattform.riscv64 .port = none := rfl

/-- The x86-64 UART is an io-port device region inside the port bound. -/
theorem uartIoX86 :
    (Plattform.x86_64.uart).bus = .ioPorts ∧
      (Plattform.x86_64.uart).window.bis ≤ 2 ^ 16 := by
  refine ⟨rfl, by decide⟩

/-- Meaning equality: on the row that has ports, admitting a port grant is
    exactly the neutral io-region condition — a held guest and a range within
    the row's port-space bound. -/
def GuestRightPortsAlsRegionAussage : Prop :=
  ∀ (frame : GuestRightFrame) (guest portStart portEnd : Nat),
    (evaluateGuestRight ⟨portRegionLimit, [], [], []⟩
      (.grantPorts portStart portEnd guest) frame).isSome ↔
      frame.guests.contains guest = true ∧ portStart ≤ portEnd ∧
        portEnd ≤ portRegionLimit

theorem guestRightPortsAlsRegion : GuestRightPortsAlsRegionAussage := by
  intro frame guest portStart portEnd
  exact guestRightGrantPortsDecision _ _ _ _ _

/-- A row without a port space refuses the port address space at elaboration:
    `address<port>` denotes nothing on it. This is the counterprogram to the
    port-region grant. -/
def GuestRightPortRefusalAussage : Prop :=
  ∀ (k : Katalog) (scope : RegionScope),
    k.plattform = Plattform.aarch64 →
    elaborate k scope (.addressType .port) = none

theorem guestRightPortRefusal : GuestRightPortRefusalAussage := by
  intro k scope hk
  have hnone : (AddressSpace.width k.plattform .port).isSome = false := by
    rw [hk]
    rfl
  simp only [elaborate, hnone, Bool.false_eq_true, dite_false]

/-- The neutral port-region grant is jointly satisfiable: an admitted grant of
    the x86 io window, and an admitted general device grant covering it. No
    compiler run, only the model's own decision function. -/
def GuestRightPortErfuellbarAussage : Prop :=
  (∃ policy frame,
    (evaluateGuestRight policy (.grantPorts 0x3F8 0x400 0) frame).isSome ∧
      policy.portLimit = 2 ^ 16) ∧
  (∃ policy frame, (evaluateGuestRight policy (.grantDevice 0 0) frame).isSome)

private def portPolicy : GuestRightPolicy :=
  ⟨portRegionLimit, [1], [0], [(0, 7)]⟩

private def portFrame : GuestRightFrame :=
  { guests := [0], devices := [0], buffers := [0, 1, 2], faultTargets := [7],
    iommuAttachments := [(7, 0)], guestMemoryBytes := 4096, rights := [],
    syscallEntries := [] }

theorem guestRightPortErfuellbar : GuestRightPortErfuellbarAussage := by
  refine ⟨⟨portPolicy, portFrame, ?_, rfl⟩, ⟨portPolicy, portFrame, ?_⟩⟩
  · rfl
  · rfl

end Gabbro.Core.Ast.LowLevel
