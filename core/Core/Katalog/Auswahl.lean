module
public import Core.Katalog.Aussen
public import Core.Katalog.Dauerhaft
public import Core.Katalog.Ereignis
public import Core.Katalog.Gleit

@[expose] public section

namespace Gabbro.Core.Katalog

/-- Closed row names. Their meanings are the corresponding catalogue declarations for the selected platform.
    `os` is the host-OS row of a hosted program (syscall semantics, scheduling fairness);
    firmware calls are never OS rows. It is the last constructor by the new-constructor rule. -/
inductive Zeile where
  | target
  | cores
  | interrupts
  | mmu
  | nativeFloat
  | loader
  | endpoint (e : Endpunkt)
  | persistence
  | dauer (id maximum : Nat)
  | zufall (id : Nat)
  | virtUnit
  | iommu
  | os
  deriving DecidableEq, Repr

/-- Hardware device endpoints answer as silicon: only they may fix answers besides the OS row.
    Firmware rows (named `firmware` rows), foreign callers (`cProcess`) and the hosted
    endpoint itself are not hardware devices. -/
def isHardwareEndpoint : Endpunkt → Bool
  | .uart | .virtio => true
  | .hosted | .cProcess | .firmware _name => false

theorem isHardwareEndpoint_uart : isHardwareEndpoint .uart = true := rfl

theorem isHardwareEndpoint_virtio : isHardwareEndpoint .virtio = true := rfl

theorem isHardwareEndpoint_firmware_sbi : isHardwareEndpoint (.firmware "sbi") = false := rfl

theorem isHardwareEndpoint_fremdprozess : isHardwareEndpoint .cProcess = false := rfl

theorem isHardwareEndpoint_hosted : isHardwareEndpoint .hosted = false := rfl

/-- The OS row: the new `os` kind, with `.endpoint .hosted` as its legacy name during the
    migration. Every other endpoint row (firmware, foreign callers, devices) is not an OS row. -/
def isOsZeile : Zeile → Bool
  | .os => true
  | .endpoint e => e == .hosted
  | .target | .cores | .interrupts | .mmu | .nativeFloat | .loader
  | .persistence | .dauer _ _ | .zufall _ | .virtUnit | .iommu => false

theorem isOsZeile_os : isOsZeile .os = true := rfl

theorem isOsZeile_hosted : isOsZeile (.endpoint .hosted) = true := rfl

theorem isOsZeile_firmware_sbi : isOsZeile (.endpoint (.firmware "sbi")) = false := by decide

theorem isOsZeile_geraet_uart : isOsZeile (.endpoint .uart) = false := by decide

def ZielZeilen : List Zeile := [.target, .cores, .interrupts, .mmu, .nativeFloat, .loader]

def Plattform.endpunkte (p : Plattform) : List Endpunkt :=
  match p with
  | .x86_64 => [.uart, .virtio, .hosted, .cProcess, .firmware "bios", .firmware "uefi"]
  | .aarch64 => [.uart, .virtio, .hosted, .cProcess, .firmware "uefi", .firmware "psci"]
  | .riscv64 => [.uart, .virtio, .hosted, .cProcess, .firmware "sbi"]

/-- Approved duration rows, in hardware cycles. The current platforms have no reviewed maxima. -/
def Plattform.dauerZeilen : Plattform → List Zeile
  | .x86_64 | .aarch64 | .riscv64 => []

theorem Plattform.dauerZeilen_leer (p : Plattform) : p.dauerZeilen = [] := by
  cases p <;> rfl

/-- Approved random-source rows (M9P): row 0 is the fair coin on every platform.
    The declared draw law behind the id is fixed by the probability layer
    (`Beobachtung.Wahrscheinlichkeit.zufallGesetz`), never by the program: a program
    selects this row by name like every other catalogue row. -/
def Plattform.zufallZeilen : Plattform → List Zeile
  | .x86_64 | .aarch64 | .riscv64 => [.zufall 0]

theorem Plattform.zufallZeilen_inhalt (p : Plattform) : p.zufallZeilen = [.zufall 0] := by
  cases p <;> rfl

def Plattform.zeilen (p : Plattform) : List Zeile :=
  ZielZeilen ++ .persistence ::
    (p.endpunkte.map Zeile.endpoint ++ p.dauerZeilen ++ (p.zufallZeilen ++ [.virtUnit, .iommu, .os]))

structure Katalog where
  plattform : Plattform
  zeilen : List Zeile
  deriving DecidableEq, Repr

def Plattform.katalog (p : Plattform) : Katalog := ⟨p, p.zeilen⟩

def Katalog.enthaelt (k : Katalog) (r : Zeile) : Prop := r ∈ k.zeilen

/-- A question is answered by a fixing row: a hardware device with its selected endpoint row,
    or the hosted question with the selected OS row. Firmware, foreign callers and all other
    outside software never fix an answer. -/
def wirdFixiert (k : Katalog) (q : Frage) : Prop :=
  (k.enthaelt (.endpoint q.endpoint) ∧ isHardwareEndpoint q.endpoint = true) ∨
    (q.endpoint = .hosted ∧ (k.enthaelt .os ∨ k.enthaelt (.endpoint .hosted)))

theorem wirdFixiert_firmware_sbi (k : Katalog) (q : Frage) (eq : q.endpoint = .firmware "sbi") :
    ¬ wirdFixiert k q := by
  intro h
  cases h with
  | inl hw =>
    rw [eq] at hw
    exact absurd hw.2 (by decide)
  | inr hos =>
    rw [eq] at hos
    exact absurd hos.1 (by decide)

theorem wirdFixiert_fremdprozess (k : Katalog) (q : Frage) (eq : q.endpoint = .cProcess) :
    ¬ wirdFixiert k q := by
  intro h
  cases h with
  | inl hw =>
    rw [eq] at hw
    exact absurd hw.2 (by decide)
  | inr hos =>
    rw [eq] at hos
    exact absurd hos.1 (by decide)

instance (k : Katalog) (r : Zeile) : Decidable (k.enthaelt r) :=
  inferInstanceAs (Decidable (r ∈ k.zeilen))

/-- Exactly the platform's approved rows may be selected, with all required base rows.
    The reviewed device windows in a full platform profile are disjoint. -/
def KatalogWohlgeformt (k : Katalog) : Prop :=
  k.zeilen.Nodup ∧
    ZielZeilen ⊆ k.zeilen ∧ k.zeilen ⊆ k.plattform.zeilen ∧
    k.plattform.ziel.gut ∧ k.plattform.systemAbi.gut k.plattform.ziel ∧
    k.plattform.uart.gut k.plattform.ziel ∧ k.plattform.virtio.gut k.plattform.ziel ∧
    k.plattform.uart.window.getrennt k.plattform.virtio.window

theorem Plattform.zeilen_nodup (p : Plattform) : p.zeilen.Nodup := by
  cases p <;>
    simp only [Plattform.zeilen, ZielZeilen, Plattform.endpunkte, Plattform.dauerZeilen,
      Plattform.zufallZeilen,
      List.append_nil, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      reduceCtorEq, Zeile.endpoint.injEq, Zeile.zufall.injEq, Endpunkt.firmware.injEq,
      String.reduceEq, false_or, not_false_eq_true, true_and]

theorem Plattform.katalog_wohlgeformt (p : Plattform) : KatalogWohlgeformt p.katalog :=
  ⟨p.zeilen_nodup, fun _ h => List.mem_append_left _ h, fun _ h => h,
    ziele_gut p, systemAbi_gut p, geraete_gut p⟩

/-- Look up a maximum in a selected row. Random-source rows carry no duration maximum.
    Approval of the selection is a separate catalogue rule. -/
def Katalog.dauerMaximum (k : Katalog) (id : Nat) : Option Nat :=
  k.zeilen.findSome? fun
    | .dauer n max => if n = id then some max else none
    | .target | .cores | .interrupts | .mmu | .nativeFloat | .loader | .endpoint _ | .persistence
    | .zufall _ | .virtUnit | .iommu | .os => none

end Gabbro.Core.Katalog
