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

/-- Low-equal catalogue starts agree on the public refusal and publish no initial memory. -/
def StartRegionNIAussage (E : Ast.Semantik.Einheit) : Prop :=
  ∀ {h₁ h₂ s₁ s₂}, Hardware E.katalog h₁ → Hardware E.katalog h₂ →
    E.ZulStart h₁ s₁ → E.ZulStart h₂ s₂ → NiedrigGleich E s₁ s₂ →
    startRegionVoll E.schranken.speicher s₁ = true →
    (I.start E s₁).2 = .error .regionVoll ∧ (I.start E s₂).2 = .error .regionVoll ∧
      LaderSicht E h₁ s₁ = none ∧ LaderSicht E h₂ s₂ = none ∧
      ladefehlerBeob E s₁ = .regionVoll ∧ ladefehlerBeob E s₂ = .regionVoll

theorem fragment_regionVoll_ni (p : Fragment) (plattform : Plattform) (grenzen : Schrankendaten Nat Rahmen) :
    StartRegionNIAussage (p.einheit plattform grenzen) := by
  intro h₁ h₂ s₁ s₂ hardware₁ hardware₂ zul₁ zul₂ niedrig voll₁
  let E := p.einheit plattform grenzen
  have voll₂ := (startRegionVoll_niedrig E niedrig).symm.trans voll₁
  have links := I.start_regionVoll E voll₁
  have rechts := I.start_regionVoll E voll₂
  refine ⟨links, rechts, ?_, ?_, ?_, ?_⟩
  · rw [LaderSicht, p.laden_ideal plattform grenzen hardware₁ zul₁, links]
    rfl
  · rw [LaderSicht, p.laden_ideal plattform grenzen hardware₂ zul₂, rechts]
    rfl
  · rw [ladefehlerBeob, if_pos voll₁]
  · rw [ladefehlerBeob, if_pos voll₂]

end Gabbro.Core.Beobachtung
