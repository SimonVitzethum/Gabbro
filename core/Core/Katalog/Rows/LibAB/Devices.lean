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
  deriving DecidableEq

/-- The constants a device's hardware row fixes: question numbers (`qbase`, `stride`), its interrupt line
    bit, the domain it starts contexts in, the purpose of its key, the point it marks, the size it walks,
    the width of its texture, and the two domains of the monitor. -/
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

/-- The program of a device under the constants of its row. -/
def Device.program (p : DeviceParams) : Device → List Instr
  | .dma => dmaProgram
  | .uart => uartProgram p.qbase p.stride
  | .nic => nicProgram p.qbase p.stride
  | .block => blockProgram p.qbase p.stride
  | .iommu => translationProgram
  | .mmu => translationProgram
  | .interruptController => interruptControllerProgram
  | .timer => timerProgram p.bit
  | .power => powerProgram p.dom
  | .rng => rngProgram p.qbase p.stride
  | .tpm => tpmProgram p.purpose
  | .persistence => persistenceProgram
  | .perfCounter => perfCounterProgram p.bit
  | .watch => watchProgram p.bit
  | .eccScrubber => eccScrubberProgram p.size
  | .timingFlush => timingFlushProgram p.point
  | .microcode => microcodeProgram p.purpose
  | .vcpu => vcpuProgram p.dom
  | .monitor => monitorProgram p.normalDom p.secureDom
  | .commandProcessor => commandProcessorProgram p.dom
  | .barrier => barrierProgram
  | .rayTracing => rayTracingProgram
  | .texture => textureProgram p.width
  | .matrix => matrixProgram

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

/-- The devices that start or wait for contexts or change their domain; every other device keeps
    authority. -/
def Device.startsOrSwitches : Device → Bool
  | .power | .vcpu | .monitor | .commandProcessor => true
  | _ => false

/-- No device creates, frees, grants, revokes, widens or quarantines a handle: every device keeps
    authority, except that the four devices of `startsOrSwitches` start contexts or change their domain. -/
theorem Device.authority (p : DeviceParams) (d : Device) :
    (d.program p).all (fun i => Instr.keepsAuthority i || (d.startsOrSwitches &&
      (Instr.keepsAuthorityButStarts i || Instr.keepsAuthorityButSwitches i))) = true := by
  cases d <;> rfl

end Gabbro.Core.LibAB
