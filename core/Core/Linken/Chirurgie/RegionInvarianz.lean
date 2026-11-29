module

public import Core.Linken.Chirurgie.SegmentStimmt

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- An environment answer changes only the global answer log and the history, never the liveness
    map: `Zustand.antwort` rewrites neither rights nor leases. -/
theorem antwort_regionLive {E : Einheit} {k run t a s spur s'}
    (step : AntwortSchritt E.einrichtung k run t a s spur s') :
    Zustand.regionLive s' = Zustand.regionLive s := by
  obtain ⟨_, _, _, next⟩ := step
  rw [next]
  rfl

/-- An interrupt delivery changes only cores, statuses, deliveries and the software queue, never
    the liveness map: `Zustellzustand` rewrites neither rights nor leases. -/
theorem interrupt_regionLive {E : Einheit} {run t id s spur s'}
    (step : UnterbrechungsSchritt E.einrichtung run t id s spur s') :
    Zustand.regionLive s' = Zustand.regionLive s := by
  obtain ⟨k, irq, c, nmi, _, _, _, _, _, _, next⟩ := step
  rw [next]
  rfl

/-- An IOMMU transition changes only the transport, the graph and the booking, never the liveness
    map. -/
theorem iommu_regionLive {k run cut offer read s spur next}
    (step : IommuSchritt k run cut offer read s spur next) :
    Zustand.regionLive next = Zustand.regionLive s := by
  rcases step with ⟨_, bus, _, _, _, _, rest⟩
  cases hact : offer.activity with
  | attempt request =>
      simp only [hact] at rest
      obtain ⟨_, _, _, _, nextEq⟩ := rest
      rw [nextEq]
      rfl
  | complete id index =>
      simp only [hact] at rest
      rcases bus.resolveCompletion s id index with _ | ⟨position, pending, location⟩
      · obtain ⟨_, _, nextEq⟩ := rest
        rw [nextEq]
        rfl
      · obtain ⟨_, _, _, _, _, nextEq⟩ := rest
        rw [nextEq]
        rfl
  | notify id index core position priority =>
      simp only [hact] at rest
      obtain ⟨_, _, _, _, _, nextEq⟩ := rest
      rw [nextEq]
      rfl

end Gabbro.Core.Linken
