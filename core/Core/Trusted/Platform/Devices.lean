module

public import Core.Trusted.Platform.DevicesIo
public import Core.Trusted.Platform.DevicesSoc
public import Core.Trusted.Platform.DevicesAccel
public import Core.Trusted.Platform.DevicesStd

/-
  The devices of the trusted base. A program declares the devices it relies on in its text
  (`declare device KIND C …`); the trusted base itself places the program of each declared device above the
  program's code, from the address `declare devicebase B` names on, moves its jump targets with it, and lets
  context `C` run it. No assumption says the real device keeps to the program of its class (a kind named for a vendor
  part names the class it is the customary instance of): at any time it may be compromised, its bus side (`busSide`)
  then takes its handles and does what an outside party may do with them, within the pages row `32 * C` leaves it;
  code of the model at or above the device base is replaced, so the model cannot change a device.
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- The devices of libAB. -/
inductive Device where
  | dma
  | uart
  | nic
  | block
  | iommu
  | mmu
  | interruptController
  | timer
  | power
  | rng
  | tpm
  | persistence
  | perfCounter
  | watch
  | eccScrubber
  | timingFlush
  | microcode
  | vcpu
  | monitor
  | commandProcessor
  | barrier
  | rayTracing
  | texture
  | matrix
  /-- A real-time clock. -/
  | rtc
  /-- A watchdog that tells the host when the program stops kicking it. -/
  | watchdog
  /-- General-purpose pins, an I2C and an SPI controller: register windows like a serial device. -/
  | gpio
  | i2c
  | spi
  /-- Command-ring controllers: a USB host controller (xHCI), a SATA controller (AHCI), an SD/MMC host and
      a virtio block device, each running the submission-queue program of a block device. -/
  | usbHost
  | sata
  | sdmmc
  | virtioBlock
  /-- Stream devices: a virtio network device, a CAN controller and an audio device, each running the
      ring program of a network card. -/
  | virtioNet
  | can
  | audio
  /-- A display that scans out a frame buffer. -/
  | display
  /-- A thermal or other sensor: outside values arrive in its cell like random words. -/
  | sensor
  /- Architecture rows: each runs the program of its device class. -/
  /-- Arm SMMUv3 (IOMMU). -/
  | smmu
  /-- Arm GICv3/v4 distributor and redistributors. -/
  | gic
  /-- Arm GIC interrupt translation service. -/
  | gicIts
  /-- Arm generic timer. -/
  | armTimer
  /-- Arm PSCI power state coordination. -/
  | psci
  /-- Arm SCMI system control. -/
  | scmi
  /-- Arm RME realms (granule protection). -/
  | rme
  /-- Arm MPAM cache and bandwidth partitioning. -/
  | mpam
  /-- Arm PMU. -/
  | armPmu
  /-- Arm debug watchpoints. -/
  | coresight
  /-- RISC-V IOMMU. -/
  | riscvIommu
  /-- RISC-V PLIC. -/
  | plic
  /-- RISC-V AIA APLIC. -/
  | aplic
  /-- RISC-V AIA IMSIC. -/
  | imsic
  /-- RISC-V ACLINT timer and software interrupts. -/
  | aclint
  /-- RISC-V SBI hart state management. -/
  | sbi
  /-- RISC-V PMP and ePMP physical memory protection. -/
  | pmp
  /-- RISC-V WorldGuard worlds. -/
  | worldGuard
  /-- RISC-V Zkr entropy source. -/
  | zkr
  /-- RISC-V hardware performance monitors. -/
  | riscvHpm
  /-- x86 Intel VT-d. -/
  | vtd
  /-- x86 AMD-Vi. -/
  | amdIommu
  /-- x86 IOAPIC. -/
  | ioapic
  /-- x86 local APIC. -/
  | lapic
  /-- x86 HPET. -/
  | hpet
  /-- x86 ACPI power management. -/
  | acpiPm
  /-- x86 RDRAND/RDSEED. -/
  | rdrand
  /-- x86 TDX and SEV-SNP trust domains. -/
  | tdx
  deriving DecidableEq

/-- The constants a device's hardware row fixes: question numbers (`qbase`, `stride`), its interrupt line (`bit`, the
    word of the line cell it raises), the domain it starts contexts in, the purpose of its key, the point it marks, the
    size it walks, the width of its texture, the two domains of the monitor, the period of its watchdog, the digest
    its microcode must hash to, and whether its interrupts keep the order of its writes (row `messageOrdered`). -/
structure DeviceParams where
  qbase : Nat := 0
  stride : Nat := 1
  bit : Nat := 1
  dom : Nat := 0
  purpose : Nat := 0
  point : Nat := 0
  size : Nat := 0
  width : Nat := 0
  normalDom : Nat := 0
  secureDom : Nat := 1
  period : Nat := 1
  digest : Nat := 0
  ordered : Bool := false

/-- The program of a device under the constants of its row. -/
def Device.program (p : DeviceParams) : Device → List Instr
  | .dma => dmaProgram
  | .uart => uartProgram p.qbase p.stride
  | .nic => nicProgram p.qbase p.stride p.size
  | .block => blockProgram p.qbase p.stride p.size
  | .iommu => translationProgram p.size p.width
  | .mmu => translationProgram p.size p.width
  | .interruptController => interruptControllerProgram p.size
  | .timer => timerProgram p.bit p.ordered
  | .power => powerProgram p.dom
  | .rng => rngProgram p.qbase p.stride
  | .tpm => tpmProgram p.purpose
  | .persistence => persistenceProgram
  | .perfCounter => perfCounterProgram p.bit p.ordered
  | .watch => watchProgram p.bit p.ordered
  | .eccScrubber => eccScrubberProgram p.size
  | .timingFlush => timingFlushProgram p.point
  | .microcode => microcodeProgram p.digest
  | .vcpu => vcpuProgram p.dom
  | .monitor => monitorProgram p.normalDom p.secureDom
  | .commandProcessor => commandProcessorProgram p.dom
  | .barrier => barrierProgram
  | .rayTracing => rayTracingProgram
  | .texture => textureProgram p.width
  | .matrix => matrixProgram
  | .rtc => rtcProgram
  | .watchdog => watchdogProgram p.period
  | .gpio => uartProgram p.qbase p.stride
  | .i2c => uartProgram p.qbase p.stride
  | .spi => uartProgram p.qbase p.stride
  | .usbHost => blockProgram p.qbase p.stride p.size
  | .sata => blockProgram p.qbase p.stride p.size
  | .sdmmc => blockProgram p.qbase p.stride p.size
  | .virtioBlock => blockProgram p.qbase p.stride p.size
  | .virtioNet => nicProgram p.qbase p.stride p.size
  | .can => nicProgram p.qbase p.stride p.size
  | .audio => nicProgram p.qbase p.stride p.size
  | .display => scanoutProgram p.size
  | .sensor => rngProgram p.qbase p.stride
  | .smmu => translationProgram p.size p.width
  | .gic => interruptControllerProgram p.size
  | .gicIts => interruptControllerProgram p.size
  | .armTimer => timerProgram p.bit p.ordered
  | .psci => powerProgram p.dom
  | .scmi => powerProgram p.dom
  | .rme => monitorProgram p.normalDom p.secureDom
  | .mpam => timingFlushProgram p.point
  | .armPmu => perfCounterProgram p.bit p.ordered
  | .coresight => watchProgram p.bit p.ordered
  | .riscvIommu => translationProgram p.size p.width
  | .plic => interruptControllerProgram p.size
  | .aplic => interruptControllerProgram p.size
  | .imsic => interruptControllerProgram p.size
  | .aclint => timerProgram p.bit p.ordered
  | .sbi => powerProgram p.dom
  | .pmp => translationProgram p.size p.width
  | .worldGuard => monitorProgram p.normalDom p.secureDom
  | .zkr => rngProgram p.qbase p.stride
  | .riscvHpm => perfCounterProgram p.bit p.ordered
  | .vtd => translationProgram p.size p.width
  | .amdIommu => translationProgram p.size p.width
  | .ioapic => interruptControllerProgram p.size
  | .lapic => interruptControllerProgram p.size
  | .hpet => timerProgram p.bit p.ordered
  | .acpiPm => powerProgram p.dom
  | .rdrand => rngProgram p.qbase p.stride
  | .tdx => monitorProgram p.normalDom p.secureDom

/-- The device delivers the lines others raise: an interrupt controller. -/
def Device.delivers : Device → Bool
  | .interruptController | .gic | .gicIts | .plic | .aplic | .imsic | .ioapic | .lapic => true
  | _ => false

/-- The constants of a device row with every misconfiguration of a standard device corrected: a stride of zero (every
    request would reuse one question and take a stale answer) becomes one; a size (a controller with no line, a scrubber
    of nothing), a width and a period of zero become one; an interrupt line is a word index, so line zero stays; a
    secure domain equal to the normal domain (no separation) becomes the domain after it. -/
def DeviceParams.normalize (p : DeviceParams) : DeviceParams :=
  { p with stride := max 1 p.stride, size := max 1 p.size, width := max 1 p.width,
           period := max 1 p.period,
           secureDom := if p.secureDom = p.normalDom then p.normalDom + 1 else p.secureDom }

/-- An instruction moved by `b` addresses: its jump targets move with it. -/
def Instr.shift (b : Nat) : Instr → Instr
  | .jump t => .jump (t + b)
  | .branch r t => .branch r (t + b)
  | i => i

/-- Code from a list of instructions, with one entry address for every context. -/
def Code.ofList (is : List Instr) (entry : Ctx → Nat) : Code :=
  { instr := fun a => is[a]?, entry := entry }

/-- The program `prog` linked with the device code `dev` placed at address `b`; the contexts `isDev`
    start at their device entry, all others at their program entry. -/
def link (prog dev : Code) (b : Nat) (isDev : Ctx → Bool) : Code :=
  { instr := fun a => if a < b then prog.instr a else (dev.instr (a - b)).map (Instr.shift b)
    entry := fun c => if isDev c then dev.entry c + b else prog.entry c }

/-- The code `code` with the devices `devs` placed from address `b` on, one after the other, each run by its context. -/
def withDevices (code : Code) : Nat → List (Device × Ctx × DeviceParams) → Code
  | _, [] => code
  | b, (d, c, p) :: rest =>
    withDevices (link code (Code.ofList (d.program p) fun _ => 0) b fun c' => c' == c)
      (b + (d.program p).length) rest

end Gabbro.Core.LibAB
