module

public import Core.Trusted.Platform.Devices
@[expose] public section
namespace Gabbro.Core.Ref
/-
  The name of each device kind, as `deviceOfName` reads it: `nameOfDevice` is the inverse
  printer of the lookup table in `Decl/Text`, and `deviceOfName_nameOfDevice` is its round trip.
  Staged: this module enters the trusted base with the round trip leg, when a goal leg reads it.
-/
/-- The word naming a device kind, as `deviceOfName` reads it. -/
def nameOfDevice : Gabbro.Core.LibAB.Device → List Char
  | .dma => "dma".toList
  | .uart => "uart".toList
  | .rtc => "rtc".toList
  | .watchdog => "watchdog".toList
  | .gpio => "gpio".toList
  | .i2c => "i2c".toList
  | .spi => "spi".toList
  | .usbHost => "usbHost".toList
  | .sata => "sata".toList
  | .sdmmc => "sdmmc".toList
  | .virtioBlock => "virtioBlock".toList
  | .virtioNet => "virtioNet".toList
  | .can => "can".toList
  | .audio => "audio".toList
  | .display => "display".toList
  | .sensor => "sensor".toList
  | .smmu => "smmu".toList
  | .gic => "gic".toList
  | .gicIts => "gicIts".toList
  | .armTimer => "armTimer".toList
  | .psci => "psci".toList
  | .scmi => "scmi".toList
  | .rme => "rme".toList
  | .mpam => "mpam".toList
  | .armPmu => "armPmu".toList
  | .coresight => "coresight".toList
  | .riscvIommu => "riscvIommu".toList
  | .plic => "plic".toList
  | .aplic => "aplic".toList
  | .imsic => "imsic".toList
  | .aclint => "aclint".toList
  | .sbi => "sbi".toList
  | .pmp => "pmp".toList
  | .worldGuard => "worldGuard".toList
  | .zkr => "zkr".toList
  | .riscvHpm => "riscvHpm".toList
  | .vtd => "vtd".toList
  | .amdIommu => "amdIommu".toList
  | .ioapic => "ioapic".toList
  | .lapic => "lapic".toList
  | .hpet => "hpet".toList
  | .acpiPm => "acpiPm".toList
  | .rdrand => "rdrand".toList
  | .tdx => "tdx".toList
  | .nic => "nic".toList
  | .block => "block".toList
  | .iommu => "iommu".toList
  | .mmu => "mmu".toList
  | .interruptController => "interruptController".toList
  | .timer => "timer".toList
  | .power => "power".toList
  | .rng => "rng".toList
  | .tpm => "tpm".toList
  | .persistence => "persistence".toList
  | .perfCounter => "perfCounter".toList
  | .watch => "watch".toList
  | .eccScrubber => "eccScrubber".toList
  | .timingFlush => "timingFlush".toList
  | .microcode => "microcode".toList
  | .vcpu => "vcpu".toList
  | .monitor => "monitor".toList
  | .commandProcessor => "commandProcessor".toList
  | .barrier => "barrier".toList
  | .rayTracing => "rayTracing".toList
  | .texture => "texture".toList
  | .matrix => "matrix".toList

end Gabbro.Core.Ref
