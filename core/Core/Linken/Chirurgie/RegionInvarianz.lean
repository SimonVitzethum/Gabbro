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
      cases hres : bus.resolveCompletion s id index
      · rw [hres] at rest
        obtain ⟨_, _, nextEq⟩ := rest
        rw [nextEq]
        rfl
      · rw [hres] at rest
        obtain ⟨label, _, _, nextEq⟩ := rest
        rw [nextEq]
        rfl
  | notify id index core position priority =>
      simp only [hact] at rest
      obtain ⟨atIndex, fault, _, _, nextEq⟩ := rest
      rw [nextEq]
      rfl

/-- A private context step of the linked whole leaves the liveness map untouched. The rule gives
    the frame transfer `b.nach`, and the machine execution of a private action keeps the rights and
    leases of that frame. -/
theorem kontext_regionLive (plan : Bauplan)
    (hpriv : ∀ b ∈ (verknuepfteFragmente plan).code, b.Privat)
    {run : HwLauf} {t : Nat} {s s' u : Zustand}
    {p : Plan} {spur : SchrittSpur Zelle Int} {c : Kontext} {w : PUnit} :
    let E := (verknuepfteFragmente plan).einheit plan.plattform
    I.Schritt E.einrichtung E.system E.katalog run t s (.kontext c w, spur) s' →
    Zustand.regionLive s' = Zustand.regionLive s := by
  dsimp only
  intro step
  cases step with
  | kontext keinAbsturz bereit regel aus =>
      obtain ⟨b, head, idealStep⟩ := regel
      have idealPrivat : b.ideal c s w [p] u := by
        simpa only [system, Schrittform.regel, Schrittform.mitStapelgrenze, Befehl.ideal] using idealStep
      have hbmem : b ∈ (verknuepfteFragmente plan).code := kopf_mem head
      have hbpriv : b.Privat := hpriv b hbmem
      obtain ⟨_, hnach⟩ := (b.ideal_privat hbpriv c s w [p] u).1 idealPrivat
      have hregel : b.impl c s w [p] u :=
        (b.impl_privat hbpriv c s w [p] u).2 ⟨rfl, hnach⟩
      have hfull := b.vollzug_genau_privat hbpriv
        (e := ((verknuepfteFragmente plan).einheit plan.plattform).einrichtung) hregel aus
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hrechte, _, hleihen, _, _, _⟩ := hfull
      rw [hrechte, hleihen, hnach]
      rfl

end Gabbro.Core.Linken
