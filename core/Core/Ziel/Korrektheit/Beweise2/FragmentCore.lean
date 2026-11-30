/-
  File:      core/Core/Beobachtung/Fluss/FragmentCore.lean
  Subject:   M10, PERFECT-MODEL §2.4 — the loader and coupling-start obligations for fragment units
             under the hardware-only premise. The loader row is already a `HardwareCore` row, so the
             core chain needs no environment row at this boundary.
-/
module

public import Core.Ziel.Korrektheit.Beweise2.SatzCore
public import Core.Beobachtung.Fluss.Fragment

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Ast.Semantik (Fragment)

/-- Low-equal starts agree on the public initial state of a fragment under `HardwareCore`. -/
theorem fragmentLaderNICore (p : Fragment) (plattform : Plattform)
    (quelle : StartFlussLokal (p.einheit plattform)) : LaderNIPflichtCore (p.einheit plattform) := by
  intro h₁ h₂ s₁ s₂ hw₁ hw₂ zul₁ zul₂ _ start
  rw [LaderSicht, LaderSicht, fragment_geladen p plattform hw₁ zul₁,
    fragment_geladen p plattform hw₂ zul₂]
  have q := quelle s₁ s₂ start
  exact congrArg some (funext fun x => q.2.2.1 x)

/-- The coupling starts from every admitted core comparison of a fragment. -/
theorem fragmentStartNICore (p : Fragment) (plattform : Plattform) :
    StartFlussLokal (p.einheit plattform) → StartNIPflichtCore (E := p.einheit plattform) := by
  intro quelle h₁ h₂ ρ₁ ρ₂ vergleich predictor
  have lad₁ := fragment_geladen p plattform vergleich.links.1 vergleich.links.2.2.1
  have lad₂ := fragment_geladen p plattform vergleich.rechts.1 vergleich.rechts.2.2.1
  have z₁ : ρ₁.zeit.zustand 0 = some (I.startzustand (p.einheit plattform) ρ₁.start).2 := by
    rw [vergleich.links.anfang, lad₁]
  have z₂ : ρ₂.zeit.zustand 0 = some (I.startzustand (p.einheit plattform) ρ₂.start).2 := by
    rw [vergleich.rechts.anfang, lad₂]
  have q := quelle ρ₁.start ρ₂.start vergleich.start
  have assignEq : ρ₁.start.assignment = ρ₂.start.assignment :=
    congrArg (fun proj => proj.2.1) vergleich.start
  have regionsEq : ρ₁.start.regions = ρ₂.start.regions :=
    congrArg (fun proj => proj.2.2.1) vergleich.start
  have kanaeleEq : p.oeffentlicheKanaele ρ₁.start = p.oeffentlicheKanaele ρ₂.start :=
    congrArg (fun view => view.2.1) (congrArg (fun proj => proj.2.2.2.2) vergleich.start)
  have startdatenEq : (p.einheit plattform).startdaten ρ₁.start =
      (p.einheit plattform).startdaten ρ₂.start := by
    simp only [Fragment.einheit]
    rw [congrFun assignEq 0, regionsEq, kanaeleEq]
  have laderEq : LaderSicht (p.einheit plattform) h₁ ρ₁.start =
      LaderSicht (p.einheit plattform) h₂ ρ₂.start := by
    rw [LaderSicht, LaderSicht, lad₁, lad₂]
    exact congrArg some (funext fun x => q.2.2.1 x)
  have anf₁ := anfangsbeobCore (p.einheit plattform) ρ₁ h₁ vergleich.links predictor
  have anf₂ := anfangsbeobCore (p.einheit plattform) ρ₂ h₂ vergleich.rechts predictor
  have fehler := ladefehlerBeob_niedrig vergleich.start
  refine ⟨?_, ?_, ?_⟩
  · rw [anf₁, anf₂, laderEq, fehler, List.take_length]
    exact .cons (.gleich _) .nil
  · intro v w hv hw
    rw [z₁] at hv
    rw [z₂] at hw
    obtain rfl := Option.some.inj hv
    obtain rfl := Option.some.inj hw
    have kerneEq : (I.startzustand (p.einheit plattform) ρ₁.start).2.kerne =
        (I.startzustand (p.einheit plattform) ρ₂.start).2.kerne := by
      show ((p.einheit plattform).startdaten ρ₁.start).kerne =
        ((p.einheit plattform).startdaten ρ₂.start).kerne
      rw [startdatenEq]
    refine ⟨q, rfl, rfl, kerneEq, rfl, rfl⟩
  · rw [anf₁, anf₂, laderEq, fehler]

end Gabbro.Core.Beobachtung
