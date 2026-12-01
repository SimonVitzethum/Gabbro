module
public import Core.Katalog.Seiten

@[expose] public section

namespace Gabbro.Core.Katalog

/-- Observations of physical core availability. A parked core is still offered hardware opportunities. -/
def kerneSchreiten (anzahl : Nat) (spur : Nat → Option Nat) : Prop :=
  (∀ i k, spur i = some k → k < anzahl) ∧
    ∀ k, k < anzahl → ∀ ab, ∃ i, ab ≤ i ∧ spur i = some k

theorem kerneSchreiten_reihum {anzahl : Nat} (positive : 0 < anzahl) :
    kerneSchreiten anzahl (fun i => some (i % anzahl)) := by
  constructor
  · intro i k assigned
    exact (Option.some.inj assigned) ▸ Nat.mod_lt i positive
  · intro k hk cut
    have later : cut ≤ anzahl * cut :=
      Nat.mul_comm cut anzahl ▸ Nat.le_mul_of_pos_right cut positive
    refine ⟨anzahl * cut + k, Nat.le_trans later (Nat.le_add_right _ _), ?_⟩
    simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hk]

inductive Unterbrechung where

  | maskierbar (line priority : Nat)
  | nmi
  | machineCheck
  deriving DecidableEq, Repr

structure Maske where
  normale : Bool
  minimum : Nat
  nmiAktiv : Bool
  machineCheckAktiv : Bool
  /-- Maskable lines not yet acknowledged. x2APIC holds them in the in-service register until
      an EOI write, GICv3 holds them active until `ICC_EOIR1_EL1`, and AIA holds them until the
      IMSIC eoi register is written. The default empty list describes a controller with no
      outstanding acknowledgement. -/
  inService : List Unterbrechung := []
  deriving DecidableEq, Repr

def ZielDaten.unterstuetzt (z : ZielDaten) : Unterbrechung → Prop
  | .maskierbar line priority =>
    line < z.controller.vektoren ∧ priority < z.controller.prioritaetsStufen
  | .nmi => .nichtMaskierbar ∈ z.controller.arten
  | .machineCheck => .maschinenpruefung ∈ z.controller.arten

instance (z : ZielDaten) (u : Unterbrechung) : Decidable (z.unterstuetzt u) := by
  cases u with
  | maskierbar line priority =>
    exact inferInstanceAs
      (Decidable (line < z.controller.vektoren ∧ priority < z.controller.prioritaetsStufen))
  | nmi => exact inferInstanceAs (Decidable (.nichtMaskierbar ∈ z.controller.arten))
  | machineCheck => exact inferInstanceAs (Decidable (.maschinenpruefung ∈ z.controller.arten))

/-- Meaning preservation per row: on the x86 row every maskable line below 256 with
    priority below 256 is supported, as the former controller row decided. -/
theorem x86_unterstuetzt_maskierbar (line priority : Nat) :
    Plattform.x86_64.ziel.unterstuetzt (.maskierbar line priority) ↔
      line < 256 ∧ priority < 256 := by
  simp only [ZielDaten.unterstuetzt, Plattform.ziel]

/-- Meaning preservation per row: the x86 row raises the non-maskable and the
    machine-check lines, as the former controller row did. -/
theorem x86_unterstuetzt_nmi : Plattform.x86_64.ziel.unterstuetzt .nmi := by
  simp only [ZielDaten.unterstuetzt, Plattform.ziel]
  exact List.mem_cons_of_mem _ List.mem_cons_self

theorem x86_unterstuetzt_machineCheck :
    Plattform.x86_64.ziel.unterstuetzt .machineCheck := by
  simp only [ZielDaten.unterstuetzt, Plattform.ziel]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Meaning preservation per row: the AArch64 and RISC-V rows raise only maskable
    lines, as their former controller rows did. -/
theorem arm_unterstuetzt_nmi : ¬ Plattform.aarch64.ziel.unterstuetzt .nmi := by
  simp only [ZielDaten.unterstuetzt, Plattform.ziel, List.mem_cons, List.mem_nil_iff,
    reduceCtorEq, not_false_eq_true, false_or]

theorem riscv_unterstuetzt_machineCheck :
    ¬ Plattform.riscv64.ziel.unterstuetzt .machineCheck := by
  simp only [ZielDaten.unterstuetzt, Plattform.ziel, List.mem_cons, List.mem_nil_iff,
    reduceCtorEq, not_false_eq_true, false_or]

/-- Meaning preservation per row: on each row the new support check decides what the
    former vector bound decided, since every row carries 256 priority levels. -/
theorem unterstuetztBereich_x86 (v : Nat) :
    (Plattform.x86_64.ziel.unterstuetzt (.maskierbar v 0)) ↔ v < 256 :=
  ⟨fun h => h.1, fun h => ⟨h, by decide⟩⟩

theorem unterstuetztBereich_arm (v : Nat) :
    (Plattform.aarch64.ziel.unterstuetzt (.maskierbar v 0)) ↔ v < 1020 :=
  ⟨fun h => h.1, fun h => ⟨h, by decide⟩⟩

theorem unterstuetztBereich_riscv (v : Nat) :
    (Plattform.riscv64.ziel.unterstuetzt (.maskierbar v 0)) ↔ v < 2048 :=
  ⟨fun h => h.1, fun h => ⟨h, by decide⟩⟩

inductive Eintritt where
  | handler
  | ausstehend
  | shutdown
  deriving DecidableEq, Repr

/-- Delivery after an offered interrupt meets the core's architectural mask state and the
    controller's outstanding acknowledgements. A line in service stays pending until EOI even
    when its priority is high enough and normal interrupts are unmasked: without this the row
    would let one raise be delivered again before it is acknowledged. NMI and machine check end
    by their own return path, not by an EOI write. -/
def unterbrechungen (m : Maske) : Unterbrechung → Eintritt
  | irq@(.maskierbar _ priority) =>
    if decide (irq ∈ m.inService) || m.normale || priority < m.minimum then .ausstehend else .handler
  | .nmi => if m.nmiAktiv then .ausstehend else .handler
  | .machineCheck => if m.machineCheckAktiv then .shutdown else .handler

/-- An EOI clears the in-service line, after which the controller may deliver it again. -/
def Maske.quittiere (m : Maske) (irq : Unterbrechung) : Maske :=
  { m with inService := m.inService.filter (fun x => ! (x == irq)) }

theorem quittiere_entfernt (m : Maske) (irq : Unterbrechung) :
    irq ∉ (m.quittiere irq).inService := by
  simp only [Maske.quittiere, List.mem_filter, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, and_false, not_false_eq_true]

theorem eoi_stellt_zustellung_wieder (m : Maske) (vektor prioritaet : Nat)
    (unmasked : m.normale = false) (genuegend : m.minimum ≤ prioritaet)
    (imDienst : (.maskierbar vektor prioritaet : Unterbrechung) ∈ m.inService) :
    unterbrechungen m (.maskierbar vektor prioritaet) = .ausstehend ∧
    unterbrechungen (m.quittiere (.maskierbar vektor prioritaet))
      (.maskierbar vektor prioritaet) = .handler := by
  let irq : Unterbrechung := .maskierbar vektor prioritaet
  have hvor : decide (irq ∈ m.inService) = true := decide_eq_true_eq.mpr imDienst
  have hnach : decide (irq ∈ (m.quittiere irq).inService) = false :=
    decide_eq_false_iff_not.mpr (by exact quittiere_entfernt m irq)
  have hprio : decide (prioritaet < m.minimum) = false :=
    decide_eq_false_iff_not.mpr (Nat.not_lt.mpr genuegend)
  have hnorm : (m.quittiere irq).normale = false := by
    simp only [Maske.quittiere, unmasked]
  have hprioNach : decide (prioritaet < (m.quittiere irq).minimum) = false := by
    change decide (prioritaet < m.minimum) = false
    exact hprio
  constructor
  · simp only [irq] at hvor ⊢
    simp only [unterbrechungen, hvor, Bool.true_or, ite_true]
  · simp only [irq] at hnach hnorm hprioNach ⊢
    simp only [unterbrechungen, hnach, hnorm, hprioNach, Bool.false_or, Bool.or_false,
      Bool.false_eq_true, if_false, ite_false]

theorem nmi_unabhaengig (m : Maske) :
    unterbrechungen { m with normale := true } .nmi = unterbrechungen m .nmi := rfl

/-- The per-platform counter row: the bound register and the trap line the hardware raises
    when a cycle counter reaches the bound. Every current row carries a 32-bit bound register
    and raises trap line 32 at priority 0, a line every row supports. -/
structure ZaehlerZeile where
  schranke : Nat
  trap : Unterbrechung
  deriving DecidableEq, Repr

/-- The counter row of each platform (a named hardware assumption the program selects, never
    one it writes). -/
def Plattform.zaehlerZeile : Plattform → ZaehlerZeile
  | .x86_64 => ⟨4294967295, .maskierbar 32 0⟩
  | .aarch64 => ⟨4294967295, .maskierbar 32 0⟩
  | .riscv64 => ⟨4294967295, .maskierbar 32 0⟩

/-- Every platform row supports its own trap line. -/
theorem Plattform.zaehlerZeile_unterstuetzt (p : Plattform) :
    p.ziel.unterstuetzt p.zaehlerZeile.trap := by
  cases p <;>
    simp only [Plattform.zaehlerZeile, Plattform.ziel, ZielDaten.unterstuetzt] <;>
    omega

def laderStart {α : Type} (starts : List α) (i : Nat) : Option α := starts[i]?

/-- Byte and entry observations at an image loader's boundary. Entry addresses are image data. -/
structure Ladebild where
  format : Bildbeschreibung
  bildBytes : Nat → Option UInt8
  startBytes : Nat → Option UInt8
  eintraege : List Nat
  starts : Nat → Option Nat

def lader (z : ZielDaten) (bild : Ladebild) : Prop :=
  bild.format ∈ z.imageFormats ∧
  (∀ a b, bild.bildBytes a = some b → a < 2 ^ z.physicalBits ∧ bild.startBytes a = some b) ∧
  (∀ entry ∈ bild.eintraege, ∃ byte, bild.bildBytes entry = some byte) ∧
  ∀ i, bild.starts i = laderStart bild.eintraege i

theorem lader_start (h : lader z bild) (i : Nat) : bild.starts i = laderStart bild.eintraege i :=
  h.2.2.2 i

/-- Loader input and observations are separated so an environment cannot choose the image it must load. -/
structure Bild where
  format : Bildbeschreibung
  bytes : Nat → Option UInt8
  entries : List Nat

def Bild.gueltig (z : ZielDaten) (b : Bild) : Prop :=
  b.format ∈ z.imageFormats ∧
    (∀ a v, b.bytes a = some v → a < 2 ^ z.physicalBits) ∧
    ∀ entry ∈ b.entries, ∃ byte, b.bytes entry = some byte

structure Ladung where
  bytes : Nat → Option UInt8
  starts : Nat → Option Nat
  /-- The physical core count supplied by the selected core row at the load boundary. -/
  kernzahl : Nat := 0

def Bild.beobachtung (b : Bild) (l : Ladung) : Ladebild :=
  ⟨b.format, b.bytes, l.bytes, b.entries, l.starts⟩

def Bild.lade (b : Bild) : Ladung := ⟨b.bytes, laderStart b.entries, 0⟩

theorem Bild.lader_lade (b : Bild) (h : b.gueltig z) : lader z (b.beobachtung b.lade) :=
  ⟨h.1, fun a v hv => ⟨h.2.1 a v hv, hv⟩, h.2.2, fun _ => rfl⟩

/-- Meaning preservation per row: the loader admits exactly the former image rows.
    The x86 row loads every format, the AArch64 row every format but the boot
    sector, the RISC-V row only the executable and the flash image. -/
theorem x86_bilder :
    elfBild ∈ Plattform.x86_64.ziel.imageFormats ∧
    uefiBild ∈ Plattform.x86_64.ziel.imageFormats ∧
    bootSektorBild ∈ Plattform.x86_64.ziel.imageFormats ∧
    flashBild ∈ Plattform.x86_64.ziel.imageFormats := by
  simp only [Plattform.ziel]
  refine ⟨List.mem_cons_self,
    List.mem_cons_of_mem _ List.mem_cons_self,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

theorem aarch64_bilder :
    elfBild ∈ Plattform.aarch64.ziel.imageFormats ∧
    uefiBild ∈ Plattform.aarch64.ziel.imageFormats ∧
    flashBild ∈ Plattform.aarch64.ziel.imageFormats ∧
    bootSektorBild ∉ Plattform.aarch64.ziel.imageFormats := by
  simp only [Plattform.ziel]
  refine ⟨List.mem_cons_self,
    List.mem_cons_of_mem _ List.mem_cons_self,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
  simp only [bootSektorBild, elfBild, uefiBild, flashBild, List.mem_cons, List.mem_nil_iff,
    Bildbeschreibung.mk.injEq, String.reduceEq, false_and, false_or, not_false_eq_true]

theorem riscv_bilder :
    elfBild ∈ Plattform.riscv64.ziel.imageFormats ∧
    flashBild ∈ Plattform.riscv64.ziel.imageFormats ∧
    uefiBild ∉ Plattform.riscv64.ziel.imageFormats ∧
    bootSektorBild ∉ Plattform.riscv64.ziel.imageFormats := by
  simp only [Plattform.ziel]
  refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, ?_, ?_⟩
  · simp only [uefiBild, elfBild, flashBild, List.mem_cons, List.mem_nil_iff,
      Bildbeschreibung.mk.injEq, String.reduceEq, false_and, false_or, not_false_eq_true]
  · simp only [bootSektorBild, elfBild, flashBild, List.mem_cons, List.mem_nil_iff,
      Bildbeschreibung.mk.injEq, String.reduceEq, false_and, false_or, not_false_eq_true]

/-- The loader admits the executable image on the x86 row and refuses the boot
    sector on the RISC-V row: the former format membership, now over row data. -/
def BildBeschreibungAussage : Prop :=
  elfBild ∈ Plattform.x86_64.ziel.imageFormats ∧
  uefiBild ∈ Plattform.aarch64.ziel.imageFormats ∧
  flashBild ∈ Plattform.riscv64.ziel.imageFormats ∧
  bootSektorBild ∉ Plattform.riscv64.ziel.imageFormats ∧
  uefiBild ∉ Plattform.riscv64.ziel.imageFormats

theorem bildBeschreibung : BildBeschreibungAussage := by
  simp only [BildBeschreibungAussage, Plattform.ziel]
  refine ⟨List.mem_cons_self,
    List.mem_cons_of_mem _ List.mem_cons_self,
    List.mem_cons_of_mem _ List.mem_cons_self, ?_, ?_⟩
  · simp only [bootSektorBild, elfBild, flashBild, List.mem_cons, List.mem_nil_iff,
      Bildbeschreibung.mk.injEq, String.reduceEq, false_and, false_or, not_false_eq_true]
  · simp only [uefiBild, elfBild, flashBild, List.mem_cons, List.mem_nil_iff,
      Bildbeschreibung.mk.injEq, String.reduceEq, false_and, false_or, not_false_eq_true]

/-- The premises of the image description hold jointly: the executable image is
    valid input on the x86 row, whose loader admits it. -/
theorem bildBeschreibung_erfuellbar :
    ∃ (z : ZielDaten) (b : Bild), z.gut ∧ b.gueltig z ∧ b.format = elfBild := by
  refine ⟨Plattform.x86_64.ziel, ⟨elfBild, fun _ => none, []⟩, ziele_gut _, ⟨?_, ?_, ?_⟩, rfl⟩
  · exact List.Mem.head _
  · intro a v h
    cases h
  · intro entry h
    cases h

/-- The controller of the x86 row supports a maskable line, the non-maskable line
    and the machine-check line; the AArch64 row supports the maskable line and
    refuses the non-maskable one. -/
def SteuerungsUnterstuetzungAussage : Prop :=
  Plattform.x86_64.ziel.unterstuetzt (.maskierbar 0 0) ∧
  Plattform.x86_64.ziel.unterstuetzt .nmi ∧
  Plattform.x86_64.ziel.unterstuetzt .machineCheck ∧
  Plattform.aarch64.ziel.unterstuetzt (.maskierbar 0 0) ∧
  ¬ Plattform.aarch64.ziel.unterstuetzt .nmi

theorem steuerungsUnterstuetzung : SteuerungsUnterstuetzungAussage := by
  simp only [SteuerungsUnterstuetzungAussage, ZielDaten.unterstuetzt, Plattform.ziel]
  refine ⟨⟨by omega, by omega⟩,
    List.mem_cons_of_mem _ List.mem_cons_self,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    ⟨by omega, by omega⟩, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, reduceCtorEq, not_false_eq_true, false_or]

/-- The premises of controller support hold jointly on the x86 row: a maskable
    line at priority zero is supported. -/
theorem steuerungsUnterstuetzung_erfuellbar :
    ∃ (z : ZielDaten) (irq : Unterbrechung),
      z.gut ∧ z.unterstuetzt irq ∧ irq = .maskierbar 32 0 :=
  ⟨Plattform.x86_64.ziel, .maskierbar 32 0, ziele_gut _, by decide, rfl⟩

end Gabbro.Core.Katalog
