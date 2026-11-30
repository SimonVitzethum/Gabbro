module

public import Core.Linken.Chirurgie.Satz.SegmentStimmt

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
  unfold IommuSchritt at step
  rcases step with ⟨_, bus, _, _, _, _, rest⟩
  split at rest
  · obtain ⟨_, _, _, rfl⟩ := rest
    rfl
  · rename_i id index
    split at rest
    · obtain ⟨_, _, rfl⟩ := rest
      rfl
    · obtain ⟨label, _, _, hnext⟩ := rest
      rw [hnext]
      rfl
  · rcases rest with ⟨_, _, _, _, hex⟩
    rcases hex with ⟨atIndex, hrest⟩
    rcases hrest with ⟨fault, hrest⟩
    rcases hrest with ⟨hfind, hrest⟩
    rcases hrest with ⟨hget, hnext⟩
    rw [hnext]
    rfl

/-- The frame rule and the machine execution of a private instruction of the linked whole keep the
    liveness map. Kept separate so the step proof only has to hand over the rule and the execution. -/
theorem kontext_regionLive_regel (pl : Bauplan)
    (hpriv : ∀ b ∈ (verknuepfteFragmente pl).code, b.Privat)
    {e : Einrichtung Nat Zelle Int Nat Rahmen PUnit PUnit} {t : Nat} {c : Kontext}
    {s u s' : Zustand} {w : PUnit}
    {p : Plan} {spur : SchrittSpur Zelle Int}
    (regel : (((verknuepfteFragmente pl).einheit pl.plattform).system).ISchritt c s w [p] u)
    (aus : FuehrtSchrittAus e t c s u p spur s') :
    Zustand.regionLive s' = Zustand.regionLive s := by
  obtain ⟨b, head, idealStep⟩ := regel
  have idealPrivat : b.ideal c s w [p] u := by
    simpa only [system, Schrittform.regel, Schrittform.mitStapelgrenze, Befehl.ideal,
      Fragment.einheit, Beobachtung.Schrankendaten.leer] using idealStep
  have hbmem : b ∈ (verknuepfteFragmente pl).code := kopf_mem head
  have hbpriv : b.Privat := hpriv b hbmem
  obtain ⟨hp, hnach⟩ := (b.ideal_privat hbpriv c s w [p] u).1 idealPrivat
  have hregel : b.impl c s w [p] u :=
    (b.impl_privat hbpriv c s w [p] u).2 ⟨hp, hnach⟩
  have hfull := b.vollzug_genau_privat hbpriv (e := e) hregel aus
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hrechte, _, hleihen, _, _, _⟩ := hfull
  unfold Gabbro.Core.Ast.Semantik.Zustand.regionLive
  rw [hrechte, hleihen, hnach]
  rfl

/-- A private context step of the linked whole leaves the liveness map untouched. -/
theorem kontext_regionLive (pl : Bauplan)
    (hpriv : ∀ b ∈ (verknuepfteFragmente pl).code, b.Privat)
    {run : HwLauf} {t : Nat} {s s' : Zustand}
    {spur : SchrittSpur Zelle Int} {c : Kontext} {w : PUnit} :
    let E := (verknuepfteFragmente pl).einheit pl.plattform
    I.Schritt E.einrichtung E.system E.katalog run t s (.kontext c w, spur) s' →
    Zustand.regionLive s' = Zustand.regionLive s := by
  dsimp only
  intro step
  cases step with
  | kontext _ _ regel aus =>
      exact kontext_regionLive_regel pl hpriv regel aus

end Gabbro.Core.Linken
