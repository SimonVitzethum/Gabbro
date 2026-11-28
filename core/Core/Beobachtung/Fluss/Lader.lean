module

public import Core.Beobachtung.Fluss.Fragment

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Ast.Semantik (Fragment Rahmen)

/-- Low-equal starts agree on load success and on the public initial state if loaded. -/
theorem fragment_lader_ni (p : Fragment) (plattform : Plattform)
    (grenzen : Schrankendaten Nat Rahmen := .leer)
    (quelle : StartFlussLokal (p.einheit plattform grenzen)) :
    LaderNIPflicht (p.einheit plattform grenzen) := by
  intro h₁ h₂ s₁ s₂ hw₁ hw₂ zul₁ zul₂ _ start
  rw [LaderSicht, LaderSicht, p.laden_ideal plattform grenzen hw₁ zul₁,
    p.laden_ideal plattform grenzen hw₂ zul₂]
  have gleich := startRegionVoll_niedrig (p.einheit plattform grenzen) start
  cases test : startRegionVoll grenzen.speicher s₁ with
  | false =>
    rw [I.start_ok _ test, I.start_ok _ (gleich.symm.trans test)]
    exact congrArg some (funext (quelle s₁ s₂ start).2.2.1)
  | true =>
    rw [I.start_regionVoll _ test, I.start_regionVoll _ (gleich.symm.trans test)]

/-- A public refusal on one run fixes the complete low trace of both runs. -/
def StartRegionNIAussage (E : Ast.Semantik.Einheit) : Prop :=
  ∀ {h₁ h₂ ρ₁ ρ₂}, Vergleich E h₁ h₂ ρ₁ ρ₂ →
    (I.start E ρ₁.start).2 = .error .regionVoll →
    (I.start E ρ₂.start).2 = .error .regionVoll ∧
      ∀ p t, NiedrigeBeob E ρ₁ p t = [.regionVoll] ∧ NiedrigeBeob E ρ₂ p t = [.regionVoll]

theorem fragment_regionVoll_ni (p : Fragment) (plattform : Plattform) (grenzen : Schrankendaten Nat Rahmen) :
    StartRegionNIAussage (p.einheit plattform grenzen) := by
  intro h₁ h₂ ρ₁ ρ₂ v links
  let E := p.einheit plattform grenzen
  have voll₁ : startRegionVoll E.schranken.speicher ρ₁.start = true := by
    cases test : startRegionVoll E.schranken.speicher ρ₁.start with
    | true => rfl
    | false =>
      rw [I.start_ok E test] at links
      cases links
  have voll₂ := (startRegionVoll_niedrig E v.start).symm.trans voll₁
  have rechts := I.start_regionVoll E voll₂
  have leer₁ : ρ₁.zeit.zustand 0 = none := by
    rw [v.links.2.2.2, p.laden_ideal plattform grenzen v.links.1 v.links.2.2.1, links]
    rfl
  have leer₂ : ρ₂.zeit.zustand 0 = none := by
    rw [v.rechts.2.2.2, p.laden_ideal plattform grenzen v.rechts.1 v.rechts.2.2.1, rechts]
    rfl
  refine ⟨rechts, fun p t => ⟨?_, ?_⟩⟩
  · rw [niedrigeBeob_ladefehler E leer₁ p t, ladefehlerBeob, if_pos voll₁]
  · rw [niedrigeBeob_ladefehler E leer₂ p t, ladefehlerBeob, if_pos voll₂]

end Gabbro.Core.Beobachtung
