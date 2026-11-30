/-
  File:      core/Core/Ziel/Korrektheit/Beweise2/VergleichSpurenCore.lean
  Subject:   M10, PERFECT-MODEL §2.4 — the pinned core trace obligation, proved without a premise.
             Source acceptance fixes the origin of the unit; each origin is discharged by the
             hardware-core fragment legs, so no environment row is used anywhere.
-/
module

public import Core.Ziel.Korrektheit.Beweise2.ZielNI
public import Core.Ziel.Korrektheit.Beweise2.EinheitHerkunft
public import Core.Linken.NI

@[expose] public section

namespace Gabbro.Core.Ziel.Korrektheit

open Gabbro.Core

/-- Source acceptance fixes the origin; each origin is closed by a hardware-core fragment leg. -/
theorem vergleichSpurenCore_herkunft {E : Ast.Semantik.Einheit} (herkunft : EinheitHerkunft E)
    (accepted : Annahme.Quelle.Akzeptiert E) :
    ∀ {H₁ H₂ : Katalog.Umgebung} {ρ₁ ρ₂ : Maschine.Lauf E},
      Beobachtung.VergleichCore E H₁ H₂ ρ₁ ρ₂ →
      Beobachtung.NiedrigAequiv E (Beobachtung.NiedrigeBeob E ρ₁)
        (Beobachtung.NiedrigeBeob E ρ₂) := by
  cases herkunft with
  | quelle P t => exact Linken.vergleichSpurenCore_quelle P t accepted
  | mitInvarianten P u =>
    let p := Ast.Semantik.programmMitInvarianten u
    apply Linken.nichtinterferentCore_zu_vergleich
    by_cases rein : p.Rein
    · exact Beobachtung.akzeptiertes_fragment_niCore Beobachtung.fragmentNIBeweise p P rein accepted.regeln
    · have classes : p.KlassenRein := Ast.Semantik.programm_klassenrein u.baum
      exact zugriffNichtinterferentCore zugriffSchrittExistiert Beobachtung.zugriffFormNI
        p P ⟨classes, rein⟩ accepted.regeln
  | verlinkt plan p linked => exact Linken.vergleichSpurenCore_verlinkt plan p linked accepted

/-- The low traces of every admitted hardware-core comparison of every accepted unit agree up to
    release. This closes the obligation that hwcore4 carried as a premise of `ZielAusTeilenAussage`. -/
theorem vergleichSpurenCore : VergleichCoreSpurenAussage := by
  intro E accepted
  exact vergleichSpurenCore_herkunft (akzeptiert_herkunft accepted) accepted

end Gabbro.Core.Ziel.Korrektheit
