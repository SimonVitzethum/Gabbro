/-
  File:      core/Core/Katalog/Rows/HardwareCore/Form.lean
  Subject:   M10, PERFECT-MODEL §2.4 — the hardware-only part of the catalogue assumption.
             `HardwareCore k h` keeps every hardware row of `Hardware k h` and leaves each
             environment party free. It is the premise of refinement, the six safety properties,
             NI, `Erasure` and `TimeIsolation`; only progress needs the full `Hardware`.

  Row classification (§2.4). `Zeile` (Core/Katalog/Auswahl.lean) has thirteen kinds; the table
  records the role of each kind and the `Hardware` field that carries it.

  | Zeile kind     | Class       | §2.4 role                                  | carried by / approved through |
  |----------------|-------------|---------------------------------------------|-------------------------------|
  | `target`       | hardware    | CPU target, instruction set                | `Hardware.ziel`               |
  | `cores`        | hardware    | CPU cores                                  | `Hardware.kerne`              |
  | `interrupts`   | hardware    | interrupt controller and timers            | `Hardware.interrupts`         |
  | `mmu`          | hardware    | MMU and translation caches                 | `Hardware.mmu`, `pages`       |
  | `nativeFloat`  | hardware    | native floating point                      | `Hardware.float`              |
  | `loader`       | hardware    | image loader                               | `Hardware.lader`              |
  | `persistence`  | hardware    | timing, flush and partitioning rows        | `Hardware.persistence`        |
  | `dauer _ _`    | hardware    | timing rows                                | `Plattform.dauerZeilen`       |
  | `zufall _`     | hardware    | random sources                             | `Plattform.zufallZeilen`      |
  | `virtUnit`     | hardware    | privileged software, virtualization        | `VirtUnitAussage`             |
  | `iommu`        | hardware    | IOMMU                                      | `Plattform.zeilen`            |
  | `endpoint _`   | environment | devices as silicon (fixing, `wirdFixiert`),| `Hardware.antwort`, `dma` (fixing only) |
  |                |             | else firmware, guests, peers, foreign      | else none (unbounded events)  |
  |                |             | callers (unbounded outside events)         |                               |
  | `os`           | OS row      | host-OS syscall and scheduling contract    | `Hardware.antwort` (hosted only) |

  `isHardwareRow` decides this table: every kind except `endpoint` and `os` is a hardware
  row. The table is deliberately a classification of row KINDS. Several hardware rows that
  §2.4 lists (memory ordering, hammering defences, fault envelopes, attestation hardware,
  and the identity check of an unconfined DMA device) are not `Zeile` kinds at all; they
  live in the platform profile or in separate row families (Rows/FaultEnvelope,
  Rows/Attestation, Rows/Hammering, Rows/EccMemory). The delivery report names exactly
  where that boundary is blurry.
-/
module
public import Core.Katalog.Lauf

@[expose] public section

namespace Gabbro.Core.Katalog

/-- The hardware rows of `k` as satisfied by `h`. Every field is a hardware assumption of §2.4;
    the environment fields of `Hardware` (`antwort`, `dma`) are deliberately absent, so firmware
    services, outside software, guests, network peers and confined devices may break their rows.
    Catalogue well-formedness still ranges over all selected rows, including environment rows:
    a selected row must be an approved one. -/
structure HardwareCore (k : Katalog) (h : Umgebung) : Prop where
  katalog : KatalogWohlgeformt k
  ziel : h.ziel = k.plattform.ziel
  abi : h.systemAbi = k.plattform.systemAbi
  kerne : 0 < h.kernzahl
  float : nativeFloat h.float
  lader : ∀ b : Bild, b.gueltig h.ziel → lader h.ziel (b.beobachtung (h.lade b))
  mmu : h.translate = uebersetze h.ziel
  pages : h.pages = SeitenSchritt h.ziel
  interrupts : h.interrupt = unterbrechungen
  persistence : ∀ r s e t, h.medium r s e t ↔ k.enthaelt .persistence ∧ persistenz r s e t

/-- The decidable classification of row kinds from the table above. -/
def isHardwareRow : Zeile → Bool
  | .target | .cores | .interrupts | .mmu | .nativeFloat | .loader | .persistence
  | .dauer _ _ | .zufall _ | .virtUnit | .iommu => true
  | .endpoint _ | .os => false

theorem isHardwareRow_endpoint_false (e : Endpunkt) : isHardwareRow (.endpoint e) = false := rfl

theorem isHardwareRow_os_false : isHardwareRow .os = false := rfl

theorem isHardwareRow_iommu_true : isHardwareRow .iommu = true := rfl

end Gabbro.Core.Katalog
