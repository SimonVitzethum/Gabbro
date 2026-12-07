module

public import Core.Katalog.Rows.LibAB.Io.Dma
public import Core.Katalog.Rows.LibAB.Io.Uart
public import Core.Katalog.Rows.LibAB.Io.Nic
public import Core.Katalog.Rows.LibAB.Io.Block
public import Core.Katalog.Rows.LibAB.Platform.Translation
public import Core.Katalog.Rows.LibAB.Platform.TranslationProtocol
public import Core.Katalog.Rows.LibAB.Platform.InterruptController
public import Core.Katalog.Rows.LibAB.Platform.Timer
public import Core.Katalog.Rows.LibAB.Platform.Power
public import Core.Katalog.Rows.LibAB.Platform.Rng
public import Core.Katalog.Rows.LibAB.Platform.Tpm
public import Core.Katalog.Rows.LibAB.Platform.Persistence
public import Core.Katalog.Rows.LibAB.Platform.PerfCounter
public import Core.Katalog.Rows.LibAB.Platform.Watch
public import Core.Katalog.Rows.LibAB.Platform.EccScrubber
public import Core.Katalog.Rows.LibAB.Platform.TimingFlush
public import Core.Katalog.Rows.LibAB.Platform.Microcode
public import Core.Katalog.Rows.LibAB.Virt.Vcpu
public import Core.Katalog.Rows.LibAB.Virt.Monitor
public import Core.Katalog.Rows.LibAB.Accel.CommandProcessor
public import Core.Katalog.Rows.LibAB.Accel.Barrier
public import Core.Katalog.Rows.LibAB.Accel.RayTracing
public import Core.Katalog.Rows.LibAB.Accel.Texture
public import Core.Katalog.Rows.LibAB.Accel.Matrix
public import Core.Trusted.Platform.Devices
public import Core.Katalog.Rows.LibAB.Drivers.Generic

/-
  libAB: the catalogue of devices. Every device the plans need (LOW-LEVEL-SYNTAX-PLAN §4, PERFECT-MODEL §8.1
  and §8.6, PLAN-COMPILER-READY B11, B22, B37, B41, B44) is a program of the shared instruction set that runs
  as a context of its own; the hardware row of a device names its program and holds the one assumption about
  it: the real device acts like that program. Firmware services are not devices: they are outside parties,
  free like every outside party. The cores are the contexts of the program itself.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- A device as code. -/
def Device.code (p : DeviceParams) (d : Device) : Code := Code.ofList (d.program p) fun _ => 0

/-- The plan rows a device serves. -/
def Device.planRow : Device → String
  | .dma => "LOW-LEVEL-SYNTAX-PLAN 4.6 L2 (lend, take back)"
  | .uart => "LOW-LEVEL-SYNTAX-PLAN 4.6 L2 (device registers)"
  | .nic => "LOW-LEVEL-SYNTAX-PLAN 4.6 L2 (rings, copy from shared)"
  | .block => "LOW-LEVEL-SYNTAX-PLAN 4.6 L2 (submission queues)"
  | .iommu => "LOW-LEVEL-SYNTAX-PLAN 4.12 L16"
  | .mmu => "LOW-LEVEL-SYNTAX-PLAN 4.3 L6"
  | .interruptController => "LOW-LEVEL-SYNTAX-PLAN 4.4 L7"
  | .timer => "LOW-LEVEL-SYNTAX-PLAN 4.4 L7, 4.18 L18"
  | .power => "LOW-LEVEL-SYNTAX-PLAN 4.5 L9, 4.13 L4"
  | .rng => "PLAN-COMPILER-READY B11"
  | .tpm => "PLAN-COMPILER-READY B37"
  | .persistence => "PLAN-COMPILER-READY B22"
  | .perfCounter => "LOW-LEVEL-SYNTAX-PLAN 4.14 L7"
  | .watch => "LOW-LEVEL-SYNTAX-PLAN 4.14 L7"
  | .eccScrubber => "LOW-LEVEL-SYNTAX-PLAN 4.22 B44"
  | .timingFlush => "LOW-LEVEL-SYNTAX-PLAN 4.21 B41"
  | .microcode => "LOW-LEVEL-SYNTAX-PLAN 4.1 L4"
  | .vcpu => "LOW-LEVEL-SYNTAX-PLAN 4.11 L15"
  | .monitor => "LOW-LEVEL-SYNTAX-PLAN 4.17 L17"
  | .commandProcessor => "LOW-LEVEL-SYNTAX-PLAN 4.20 L19"
  | .barrier => "LOW-LEVEL-SYNTAX-PLAN 4.20 L19"
  | .rayTracing => "LOW-LEVEL-SYNTAX-PLAN 4.20 L19"
  | .texture => "LOW-LEVEL-SYNTAX-PLAN 4.20 L19"
  | .matrix => "LOW-LEVEL-SYNTAX-PLAN 4.20 L19"
  | .rtc => "standard device: real-time clock"
  | .watchdog => "standard device: watchdog"
  | .gpio => "standard device: GPIO"
  | .i2c => "standard device: I2C"
  | .spi => "standard device: SPI"
  | .usbHost => "standard device: USB xHCI"
  | .sata => "standard device: SATA AHCI"
  | .sdmmc => "standard device: SD/MMC"
  | .virtioBlock => "standard device: virtio block"
  | .virtioNet => "standard device: virtio net"
  | .can => "standard device: CAN"
  | .audio => "standard device: audio (HDA and I2S)"
  | .display => "standard device: display scan-out"
  | .sensor => "standard device: thermal and other sensors"
  | .smmu => "architecture row: Arm SMMUv3 (IOMMU)"
  | .gic => "architecture row: Arm GICv3/v4 distributor and redistributors"
  | .gicIts => "architecture row: Arm GIC interrupt translation service"
  | .armTimer => "architecture row: Arm generic timer"
  | .psci => "architecture row: Arm PSCI power state coordination"
  | .scmi => "architecture row: Arm SCMI system control"
  | .rme => "architecture row: Arm RME realms (granule protection)"
  | .mpam => "architecture row: Arm MPAM cache and bandwidth partitioning"
  | .armPmu => "architecture row: Arm PMU"
  | .coresight => "architecture row: Arm debug watchpoints"
  | .riscvIommu => "architecture row: RISC-V IOMMU"
  | .plic => "architecture row: RISC-V PLIC"
  | .aplic => "architecture row: RISC-V AIA APLIC"
  | .imsic => "architecture row: RISC-V AIA IMSIC"
  | .aclint => "architecture row: RISC-V ACLINT timer and software interrupts"
  | .sbi => "architecture row: RISC-V SBI hart state management"
  | .pmp => "architecture row: RISC-V PMP and ePMP physical memory protection"
  | .worldGuard => "architecture row: RISC-V WorldGuard worlds"
  | .zkr => "architecture row: RISC-V Zkr entropy source"
  | .riscvHpm => "architecture row: RISC-V hardware performance monitors"
  | .vtd => "architecture row: x86 Intel VT-d"
  | .amdIommu => "architecture row: x86 AMD-Vi"
  | .ioapic => "architecture row: x86 IOAPIC"
  | .lapic => "architecture row: x86 local APIC"
  | .hpet => "architecture row: x86 HPET"
  | .acpiPm => "architecture row: x86 ACPI power management"
  | .rdrand => "architecture row: x86 RDRAND/RDSEED"
  | .tdx => "architecture row: x86 TDX and SEV-SNP trust domains"

/-- The devices that start or wait for contexts or change their domain; every other device keeps
    authority. -/
def Device.startsOrSwitches : Device → Bool
  | .power | .vcpu | .monitor | .commandProcessor | .psci | .scmi | .rme | .sbi | .worldGuard | .acpiPm | .tdx => true
  | _ => false

/-- The devices that create cells of their own, which they never pass on: the measurement unit keeps its key
    and its register in them. -/
def Device.createsOwn : Device → Bool
  | .tpm => true
  | _ => false

/-- The devices that grant on the handles they took by forcing a context out: the vCPU unit gives a guest's
    handles back to its driver. -/
def Device.handsBack : Device → Bool
  | .vcpu => true
  | _ => false

/-- No device frees, grants, shares, revokes, widens or quarantines a handle: every device keeps authority,
    except that the devices of `startsOrSwitches` start contexts or change their domain, the devices of
    `createsOwn` create a cell of their own, and the devices of `handsBack` grant on what they took. -/
theorem Device.authority (p : DeviceParams) (d : Device) :
    (d.program p).all (fun i => Instr.keepsAuthority i || (d.startsOrSwitches &&
      (Instr.keepsAuthorityButStarts i || Instr.keepsAuthorityButSwitches i)) ||
      (d.createsOwn && match i with | .alloc .. => true | _ => false) ||
      (d.handsBack && Instr.keepsAuthorityButHandsBack i)) = true := by
  cases d <;> rfl

end Gabbro.Core.LibAB
