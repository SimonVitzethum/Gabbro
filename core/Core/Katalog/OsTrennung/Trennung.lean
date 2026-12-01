/-
  File:      core/Core/Katalog/OsTrennung/Trennung.lean
  Subject:   W2 outside-universal — the host-OS row separated from every other catalogue row.

  The goal assumes four things: user logic, the Lean kernel, the hardware rows, and the
  declared contract of the host OS of a hosted program. Every other outside software
  (firmware services, runtimes, allocators outside the OS, libraries, foreign callers,
  guests, network peers, confined devices) is neither hardware nor OS: its answers are
  unbounded outside events — EVERY value of the declared type is possible — and no
  safety, flow or erasure leg rests on them.

  This module separates the rows at the proposition level, without touching the pinned
  row inductive: `isOsEndpoint` names exactly one OS endpoint (`.hosted`: syscalls and
  scheduling of the host); every firmware endpoint (`.bios`, `.uefi`, `.psci`, `.sbi`),
  every device endpoint and `.cProcess` is a non-OS endpoint. `OsAnnahmeAussage`
  constrains ONLY the hosted answers; `FremdAntwortUnbeschraenktAussage` and
  `FirmwareAntwortUnbeschraenktAussage` show that non-OS answers range over every value
  of their declared type. The future `Zeile.os` constructor (own row kind) replaces
  `.endpoint .hosted` as the name of the OS row; firmware calls never become OS rows.
-/
module

public import Core.Katalog.Aussen
public import Core.Katalog.Lauf
public import Core.Katalog.Erfuellbar

@[expose] public section

namespace Gabbro.Core.Katalog.OsTrennung

open Gabbro.Core.Katalog

/-- The OS endpoint: the hosted program's host operating system (syscalls, scheduling).
    Every other endpoint answers for outside software that is neither hardware nor OS. -/
def isOsEndpoint : Endpunkt → Bool
  | .hosted => true
  | .uart | .virtio | .bios | .uefi | .psci | .sbi | .cProcess => false

theorem isOsEndpoint_hosted : isOsEndpoint .hosted = true := rfl

theorem isOsEndpoint_firmware_bios : isOsEndpoint .bios = false := rfl

theorem isOsEndpoint_firmware_uefi : isOsEndpoint .uefi = false := rfl

theorem isOsEndpoint_firmware_psci : isOsEndpoint .psci = false := rfl

theorem isOsEndpoint_firmware_sbi : isOsEndpoint .sbi = false := rfl

theorem isOsEndpoint_fremdprozess : isOsEndpoint .cProcess = false := rfl

theorem isOsEndpoint_geraet_uart : isOsEndpoint .uart = false := rfl

theorem isOsEndpoint_geraet_virtio : isOsEndpoint .virtio = false := rfl

/-- Exactly the hosted endpoint is the OS endpoint. -/
theorem isOsEndpoint_iff (e : Endpunkt) : isOsEndpoint e = true ↔ e = .hosted := by
  cases e <;> decide

/-- The OS row at the proposition level, until `Zeile.os` names it as its own row kind:
    the hosted endpoint row, and nothing else. Firmware rows are never OS rows. -/
def isOsRow : Zeile → Bool
  | .endpoint e => isOsEndpoint e
  | .target | .cores | .interrupts | .mmu | .nativeFloat | .loader | .persistence
  | .dauer _ _ | .zufall _ | .virtUnit | .iommu => false

theorem isOsRow_hosted : isOsRow (.endpoint .hosted) = true := rfl

theorem isOsRow_firmware_sbi : isOsRow (.endpoint .sbi) = false := rfl

theorem isOsRow_firmware_uefi : isOsRow (.endpoint .uefi) = false := rfl

theorem isOsRow_endpoint_iff (e : Endpunkt) : isOsRow (.endpoint e) = true ↔ e = .hosted := by
  simp only [isOsRow]
  exact isOsEndpoint_iff e

/-- **The host-OS assumption, and nothing else**: the catalogue is well formed and,
    where the hosted row is selected, the host answers hosted questions as the row's
    atomic answer says. No other endpoint's answers are constrained: firmware services,
    foreign callers, guests, network peers and confined devices may answer anything of
    the declared type, or never answer. -/
def OsAnnahmeAussage (k : Katalog) (h : Umgebung) : Prop :=
  KatalogWohlgeformt k ∧
    ∀ (time : Nat) (history : AussenVerlauf) (q : Frage),
      q.endpoint = .hosted → k.enthaelt (.endpoint .hosted) →
        h.politik.antwort time history q = atomar k.plattform (h.politik.sicht time history) q

/-- The full catalogue assumption implies the OS assumption: it constrains less. -/
theorem osAnnahme_schwaecher {k : Katalog} {h : Umgebung} (hw : Hardware k h) :
    OsAnnahmeAussage k h := by
  refine ⟨hw.katalog, fun time history q he sel => ?_⟩
  have sel' : k.enthaelt (.endpoint q.endpoint) := by
    rw [he]
    exact sel
  exact hw.antwort time history q sel'

/-- The OS assumption is satisfiable: the reference environment meets it. -/
theorem osAnnahme_erfuellbar :
    ∃ k h, OsAnnahmeAussage k h := by
  refine ⟨Plattform.x86_64.katalog,
    Umgebung.referenz Plattform.x86_64.katalog 2 (fun _ _ => AussenSicht.leer), ?_⟩
  apply osAnnahme_schwaecher
  exact Umgebung.referenz_hardware _ _ _ (Plattform.katalog_wohlgeformt .x86_64) (by decide)

/-- **A foreign-process answer is an unbounded outside event**: for every request and
    every response of the declared type, some outside snapshot answers exactly it.
    No safety, flow or erasure leg rests on which one arrives. -/
def FremdAntwortUnbeschraenktAussage : Prop :=
  ∀ (req resp : List UInt8), ∃ (s : AussenSicht) (q : Frage) (a : Antwort),
    q.endpoint = .cProcess ∧ q.operation = .exchange req ∧
      atomar .x86_64 s q = .antwort a ∧ a.result = .ok (.exchanged req resp)

theorem fremdAntwortUnbeschraenkt : FremdAntwortUnbeschraenktAussage := by
  intro req resp
  let handle : Handle := ⟨0, ⟨⟨.cProcess, 0⟩, 0⟩, [.invoke]⟩
  let q : Frage := ⟨.cProcess, handle, [], .exchange req⟩
  let s : AussenSicht :=
    ⟨fun _ => ⟨0, true, true, resp, fun _ => 0⟩,
      fun e i => if e = .cProcess ∧ i = 0 then some handle else none, fun _ _ => none⟩
  exact ⟨s, q, ⟨handle.origin, [handle.origin], .ok (.exchanged req resp)⟩, rfl, rfl, rfl, rfl⟩

/-- Jointly satisfiable: one request with one response. -/
theorem fremdAntwortUnbeschraenkt_erfuellbar :
    ∃ (req resp : List UInt8) (s : AussenSicht) (q : Frage) (a : Antwort),
      q.endpoint = .cProcess ∧ q.operation = .exchange req ∧
        atomar .x86_64 s q = .antwort a ∧ a.result = .ok (.exchanged req resp) := by
  obtain ⟨s, q, a, he, hop, hat, hres⟩ := fremdAntwortUnbeschraenkt [] [7]
  exact ⟨[], [7], s, q, a, he, hop, hat, hres⟩

/-- The same foreign question receives different answers: arrival is an event, not a
    function, so consumption and commit revalidation cannot be derived from the row. -/
theorem fremdAntwortUnbeschraenkt_nichtTrivial :
    ∃ (q : Frage) (r₁ r₂ : Antwort), r₁ ≠ r₂ := by
  let h : Handle := ⟨0, ⟨⟨.cProcess, 0⟩, 0⟩, [.invoke]⟩
  refine ⟨⟨.cProcess, h, [], .exchange []⟩,
    ⟨h.origin, [h.origin], .ok (.exchanged [] [])⟩,
    ⟨h.origin, [h.origin], .ok (.exchanged [] [7])⟩, ?_⟩
  intro contra
  have h01 : (0 : Nat) = 1 := congrArg (fun r : Antwort => match r.result with
    | .ok (.exchanged _ resp) => resp.length
    | _ => 0) contra
  exact Nat.noConfusion h01

/-- **A firmware answer is an unbounded outside event**: for every response of the
    declared type, some outside snapshot answers exactly it. The firmware row fixes when
    the service is offered, never which bytes arrive. -/
def FirmwareAntwortUnbeschraenktAussage : Prop :=
  ∀ (resp : List UInt8), ∃ (s : AussenSicht) (q : Frage) (a : Antwort),
    q.endpoint = .sbi ∧ q.operation = .firmware .hartStart [] ∧
      atomar .riscv64 s q = .antwort a ∧ a.result = .ok (.firmware .hartStart [] resp)

theorem firmwareAntwortUnbeschraenkt : FirmwareAntwortUnbeschraenktAussage := by
  intro resp
  let handle : Handle := ⟨0, ⟨⟨.sbi, 0⟩, 0⟩, [.invoke]⟩
  let q : Frage := ⟨.sbi, handle, [], .firmware .hartStart []⟩
  let s : AussenSicht :=
    ⟨fun _ => ⟨0, true, true, resp, fun _ => 0⟩,
      fun e i => if e = .sbi ∧ i = 0 then some handle else none, fun _ _ => none⟩
  exact ⟨s, q, ⟨handle.origin, [handle.origin], .ok (.firmware .hartStart [] resp)⟩,
    rfl, rfl, rfl, rfl⟩

/-- Jointly satisfiable: one firmware service with one response. -/
theorem firmwareAntwortUnbeschraenkt_erfuellbar :
    ∃ (resp : List UInt8) (s : AussenSicht) (q : Frage) (a : Antwort),
      q.endpoint = .sbi ∧ q.operation = .firmware .hartStart [] ∧
        atomar .riscv64 s q = .antwort a ∧ a.result = .ok (.firmware .hartStart [] resp) := by
  obtain ⟨s, q, a, he, hop, hat, hres⟩ := firmwareAntwortUnbeschraenkt [1]
  exact ⟨[1], s, q, a, he, hop, hat, hres⟩

end Gabbro.Core.Katalog.OsTrennung
