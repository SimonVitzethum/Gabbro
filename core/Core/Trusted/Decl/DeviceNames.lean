module

public import Core.Trusted.Decl.LiteralWords

@[expose] public section

namespace Gabbro.Core.Ref

/-
  The name of each device kind, as `deviceOfName` reads it: `nameOfDevice` is the inverse
  printer of the lookup table in `Decl/Text`, and `deviceOfName_nameOfDevice` is its round trip.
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

theorem deviceOfName_dma : deviceOfName (nameOfDevice .dma) = some .dma := rfl
theorem deviceOfName_uart : deviceOfName (nameOfDevice .uart) = some .uart := rfl
theorem deviceOfName_rtc : deviceOfName (nameOfDevice .rtc) = some .rtc := rfl
theorem deviceOfName_watchdog : deviceOfName (nameOfDevice .watchdog) = some .watchdog := rfl
theorem deviceOfName_gpio : deviceOfName (nameOfDevice .gpio) = some .gpio := rfl
theorem deviceOfName_i2c : deviceOfName (nameOfDevice .i2c) = some .i2c := rfl
theorem deviceOfName_spi : deviceOfName (nameOfDevice .spi) = some .spi := rfl
theorem deviceOfName_usbHost : deviceOfName (nameOfDevice .usbHost) = some .usbHost := rfl
theorem deviceOfName_sata : deviceOfName (nameOfDevice .sata) = some .sata := rfl
theorem deviceOfName_sdmmc : deviceOfName (nameOfDevice .sdmmc) = some .sdmmc := rfl
theorem deviceOfName_virtioBlock : deviceOfName (nameOfDevice .virtioBlock) = some .virtioBlock := rfl
theorem deviceOfName_virtioNet : deviceOfName (nameOfDevice .virtioNet) = some .virtioNet := rfl
theorem deviceOfName_can : deviceOfName (nameOfDevice .can) = some .can := rfl
theorem deviceOfName_audio : deviceOfName (nameOfDevice .audio) = some .audio := rfl
theorem deviceOfName_display : deviceOfName (nameOfDevice .display) = some .display := rfl
theorem deviceOfName_sensor : deviceOfName (nameOfDevice .sensor) = some .sensor := rfl
theorem deviceOfName_smmu : deviceOfName (nameOfDevice .smmu) = some .smmu := rfl
theorem deviceOfName_gic : deviceOfName (nameOfDevice .gic) = some .gic := rfl
theorem deviceOfName_gicIts : deviceOfName (nameOfDevice .gicIts) = some .gicIts := rfl
theorem deviceOfName_armTimer : deviceOfName (nameOfDevice .armTimer) = some .armTimer := rfl
theorem deviceOfName_psci : deviceOfName (nameOfDevice .psci) = some .psci := rfl
theorem deviceOfName_scmi : deviceOfName (nameOfDevice .scmi) = some .scmi := rfl
theorem deviceOfName_rme : deviceOfName (nameOfDevice .rme) = some .rme := rfl
theorem deviceOfName_mpam : deviceOfName (nameOfDevice .mpam) = some .mpam := rfl
theorem deviceOfName_armPmu : deviceOfName (nameOfDevice .armPmu) = some .armPmu := rfl
theorem deviceOfName_coresight : deviceOfName (nameOfDevice .coresight) = some .coresight := rfl
theorem deviceOfName_riscvIommu : deviceOfName (nameOfDevice .riscvIommu) = some .riscvIommu := rfl
theorem deviceOfName_plic : deviceOfName (nameOfDevice .plic) = some .plic := rfl
theorem deviceOfName_aplic : deviceOfName (nameOfDevice .aplic) = some .aplic := rfl
theorem deviceOfName_imsic : deviceOfName (nameOfDevice .imsic) = some .imsic := rfl
theorem deviceOfName_aclint : deviceOfName (nameOfDevice .aclint) = some .aclint := rfl
theorem deviceOfName_sbi : deviceOfName (nameOfDevice .sbi) = some .sbi := rfl
theorem deviceOfName_pmp : deviceOfName (nameOfDevice .pmp) = some .pmp := rfl
theorem deviceOfName_worldGuard : deviceOfName (nameOfDevice .worldGuard) = some .worldGuard := rfl
theorem deviceOfName_zkr : deviceOfName (nameOfDevice .zkr) = some .zkr := rfl
theorem deviceOfName_riscvHpm : deviceOfName (nameOfDevice .riscvHpm) = some .riscvHpm := rfl
theorem deviceOfName_vtd : deviceOfName (nameOfDevice .vtd) = some .vtd := rfl
theorem deviceOfName_amdIommu : deviceOfName (nameOfDevice .amdIommu) = some .amdIommu := rfl
theorem deviceOfName_ioapic : deviceOfName (nameOfDevice .ioapic) = some .ioapic := rfl
theorem deviceOfName_lapic : deviceOfName (nameOfDevice .lapic) = some .lapic := rfl
theorem deviceOfName_hpet : deviceOfName (nameOfDevice .hpet) = some .hpet := rfl
theorem deviceOfName_acpiPm : deviceOfName (nameOfDevice .acpiPm) = some .acpiPm := rfl
theorem deviceOfName_rdrand : deviceOfName (nameOfDevice .rdrand) = some .rdrand := rfl
theorem deviceOfName_tdx : deviceOfName (nameOfDevice .tdx) = some .tdx := rfl
theorem deviceOfName_nic : deviceOfName (nameOfDevice .nic) = some .nic := rfl
theorem deviceOfName_block : deviceOfName (nameOfDevice .block) = some .block := rfl
theorem deviceOfName_iommu : deviceOfName (nameOfDevice .iommu) = some .iommu := rfl
theorem deviceOfName_mmu : deviceOfName (nameOfDevice .mmu) = some .mmu := rfl
theorem deviceOfName_interruptController : deviceOfName (nameOfDevice .interruptController) = some .interruptController := rfl
theorem deviceOfName_timer : deviceOfName (nameOfDevice .timer) = some .timer := rfl
theorem deviceOfName_power : deviceOfName (nameOfDevice .power) = some .power := rfl
theorem deviceOfName_rng : deviceOfName (nameOfDevice .rng) = some .rng := rfl
theorem deviceOfName_tpm : deviceOfName (nameOfDevice .tpm) = some .tpm := rfl
theorem deviceOfName_persistence : deviceOfName (nameOfDevice .persistence) = some .persistence := rfl
theorem deviceOfName_perfCounter : deviceOfName (nameOfDevice .perfCounter) = some .perfCounter := rfl
theorem deviceOfName_watch : deviceOfName (nameOfDevice .watch) = some .watch := rfl
theorem deviceOfName_eccScrubber : deviceOfName (nameOfDevice .eccScrubber) = some .eccScrubber := rfl
theorem deviceOfName_timingFlush : deviceOfName (nameOfDevice .timingFlush) = some .timingFlush := rfl
theorem deviceOfName_microcode : deviceOfName (nameOfDevice .microcode) = some .microcode := rfl
theorem deviceOfName_vcpu : deviceOfName (nameOfDevice .vcpu) = some .vcpu := rfl
theorem deviceOfName_monitor : deviceOfName (nameOfDevice .monitor) = some .monitor := rfl
theorem deviceOfName_commandProcessor : deviceOfName (nameOfDevice .commandProcessor) = some .commandProcessor := rfl
theorem deviceOfName_barrier : deviceOfName (nameOfDevice .barrier) = some .barrier := rfl
theorem deviceOfName_rayTracing : deviceOfName (nameOfDevice .rayTracing) = some .rayTracing := rfl
theorem deviceOfName_texture : deviceOfName (nameOfDevice .texture) = some .texture := rfl
theorem deviceOfName_matrix : deviceOfName (nameOfDevice .matrix) = some .matrix := rfl

/-- Every device kind's name reads back to the kind. -/
theorem deviceOfName_nameOfDevice (d : Gabbro.Core.LibAB.Device) :
    deviceOfName (nameOfDevice d) = some d := by
  cases d with
  | dma => exact deviceOfName_dma
  | uart => exact deviceOfName_uart
  | rtc => exact deviceOfName_rtc
  | watchdog => exact deviceOfName_watchdog
  | gpio => exact deviceOfName_gpio
  | i2c => exact deviceOfName_i2c
  | spi => exact deviceOfName_spi
  | usbHost => exact deviceOfName_usbHost
  | sata => exact deviceOfName_sata
  | sdmmc => exact deviceOfName_sdmmc
  | virtioBlock => exact deviceOfName_virtioBlock
  | virtioNet => exact deviceOfName_virtioNet
  | can => exact deviceOfName_can
  | audio => exact deviceOfName_audio
  | display => exact deviceOfName_display
  | sensor => exact deviceOfName_sensor
  | smmu => exact deviceOfName_smmu
  | gic => exact deviceOfName_gic
  | gicIts => exact deviceOfName_gicIts
  | armTimer => exact deviceOfName_armTimer
  | psci => exact deviceOfName_psci
  | scmi => exact deviceOfName_scmi
  | rme => exact deviceOfName_rme
  | mpam => exact deviceOfName_mpam
  | armPmu => exact deviceOfName_armPmu
  | coresight => exact deviceOfName_coresight
  | riscvIommu => exact deviceOfName_riscvIommu
  | plic => exact deviceOfName_plic
  | aplic => exact deviceOfName_aplic
  | imsic => exact deviceOfName_imsic
  | aclint => exact deviceOfName_aclint
  | sbi => exact deviceOfName_sbi
  | pmp => exact deviceOfName_pmp
  | worldGuard => exact deviceOfName_worldGuard
  | zkr => exact deviceOfName_zkr
  | riscvHpm => exact deviceOfName_riscvHpm
  | vtd => exact deviceOfName_vtd
  | amdIommu => exact deviceOfName_amdIommu
  | ioapic => exact deviceOfName_ioapic
  | lapic => exact deviceOfName_lapic
  | hpet => exact deviceOfName_hpet
  | acpiPm => exact deviceOfName_acpiPm
  | rdrand => exact deviceOfName_rdrand
  | tdx => exact deviceOfName_tdx
  | nic => exact deviceOfName_nic
  | block => exact deviceOfName_block
  | iommu => exact deviceOfName_iommu
  | mmu => exact deviceOfName_mmu
  | interruptController => exact deviceOfName_interruptController
  | timer => exact deviceOfName_timer
  | power => exact deviceOfName_power
  | rng => exact deviceOfName_rng
  | tpm => exact deviceOfName_tpm
  | persistence => exact deviceOfName_persistence
  | perfCounter => exact deviceOfName_perfCounter
  | watch => exact deviceOfName_watch
  | eccScrubber => exact deviceOfName_eccScrubber
  | timingFlush => exact deviceOfName_timingFlush
  | microcode => exact deviceOfName_microcode
  | vcpu => exact deviceOfName_vcpu
  | monitor => exact deviceOfName_monitor
  | commandProcessor => exact deviceOfName_commandProcessor
  | barrier => exact deviceOfName_barrier
  | rayTracing => exact deviceOfName_rayTracing
  | texture => exact deviceOfName_texture
  | matrix => exact deviceOfName_matrix

/-- The name word of every device kind is a word. -/
theorem wordOk_nameOfDevice (d : Gabbro.Core.LibAB.Device) :
    WordOk (nameOfDevice d) := by
  cases d with
  | dma => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl <;> rfl)
  | uart => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl <;> rfl)
  | rtc => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl <;> rfl)
  | watchdog => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | gpio => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl <;> rfl)
  | i2c => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl <;> rfl)
  | spi => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl <;> rfl)
  | usbHost => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | sata => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl <;> rfl)
  | sdmmc => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)
  | virtioBlock => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | virtioNet => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | can => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl <;> rfl)
  | audio => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)
  | display => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | sensor => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | smmu => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl <;> rfl)
  | gic => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl <;> rfl)
  | gicIts => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | armTimer => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | psci => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl <;> rfl)
  | scmi => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl <;> rfl)
  | rme => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl <;> rfl)
  | mpam => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl <;> rfl)
  | armPmu => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | coresight => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | riscvIommu => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | plic => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl <;> rfl)
  | aplic => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)
  | imsic => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)
  | aclint => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | sbi => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl <;> rfl)
  | pmp => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl <;> rfl)
  | worldGuard => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | zkr => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl <;> rfl)
  | riscvHpm => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | vtd => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl <;> rfl)
  | amdIommu => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | ioapic => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | lapic => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)
  | hpet => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl <;> rfl)
  | acpiPm => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | rdrand => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | tdx => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl <;> rfl)
  | nic => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl <;> rfl)
  | block => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)
  | iommu => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)
  | mmu => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl <;> rfl)
  | interruptController => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | timer => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)
  | power => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)
  | rng => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl <;> rfl)
  | tpm => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl <;> rfl)
  | persistence => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | perfCounter => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | watch => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)
  | eccScrubber => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | timingFlush => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | microcode => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | vcpu => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl <;> rfl)
  | monitor => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | commandProcessor => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | barrier => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | rayTracing => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | texture => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
  | matrix => refine wordOk_of_all_isAlphanum (by simp only [nameOfDevice, String.reduceToList]; exact List.cons_ne_nil _ _) (by intro c hc; simp only [nameOfDevice, String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)


/-- A device name is not a decimal word. -/
theorem natOfChars_nameOfDevice (d : Gabbro.Core.LibAB.Device) :
    natOfChars (nameOfDevice d) = none := by
  cases d <;> rfl


end Gabbro.Core.Ref
