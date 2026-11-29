module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Linear.Restlinear
import Core.Ast.LowLevel.Proofs.EnvironmentSatisfiability
import Core.Sicherheit.Praefix
import Core.Sicherheit.Laufkonstruktion

public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The raw linear row obligation is false. A unit without a main function has
    no residual profile, yet its final `.ende` instruction is a counted linear
    tick on an active frame. -/
theorem linearZeilenPflicht_widerlegt : ¬ linearZeilenPflicht := by
  let u : UnitMitSchranken := ⟨⟨[], .done⟩, Schrankendeklaration.leer⟩
  let E := einheitMitSchranken .x86_64 u
  let H := Hosted.umgebung []
  let hw := Hosted.hardware []
  let event : SchrittWahl PUnit × SchrittSpur Zelle Int := (.kontext eintritt (), ⟨[], []⟩)
  have hardware : Hardware E.katalog H := Hosted.erlaubt []
  obtain ⟨s, zul⟩ := zulStart_erfuellbar hardware Sicherheit.Laufkonstruktion.bild_gueltig
  obtain ⟨k, assigned⟩ := zul.2.2.1 0 (Nat.zero_lt_succ _)
  have kZero : k = 0 := Nat.lt_one_iff.mp (zul.2.2.2.1 0 k assigned).2
  subst k
  let before := (I.startzustand E s).2
  have dispatch : (before.kerne 0).laeuft = some eintritt := by
    change (if some 0 = s.assignment 0 then some eintritt else none) = some eintritt
    rw [assigned, if_pos rfl]
  let b : Befehl := .ende
  let sBefore : Zustand := { before with
    lokal := Function.update before.lokal eintritt { before.lokal eintritt with pc := 1 } }
  have ready : KannSchreiten hw 0 eintritt sBefore := ⟨0, rfl, dispatch, rfl⟩
  have head : E.system.kopf sBefore eintritt = some b := by
    rfl
  have localInstruction : b.Privat := Or.inl rfl
  have normal : (hw.angebot 0).crash = false := rfl
  have executed := b.vollzug E.einrichtung 0 eintritt sBefore localInstruction
  rw [b.maschinennach_lokal_ruf (Or.inl rfl : b.klasse = .lokal ∨ b.klasse = .ruf)] at executed
  let after := b.nach eintritt sBefore
  have first : Lauffolge E hw 0 (some sBefore) event (some after) :=
    .schritt (.kontext normal ready
      ⟨b, head, (b.impl_privat localInstruction eintritt sBefore () [_] after).2 ⟨rfl, rfl⟩⟩
      executed)
  obtain ⟨rest, initial⟩ := Zeitlauf.existiert (fun t => Lauffolge E hw (t + 1)) (some after)
  let zeit := Sicherheit.voran rest (some sBefore) event (initial.symm ▸ first)
  let ρ : Lauf E := ⟨s, hw, zeit⟩
  have tick : KostenEigentakt ρ 0 eintritt sBefore after b :=
    ⟨rfl, initial, ⟨⟨[], []⟩, rfl⟩, head⟩
  have art : kostenTaktart b = .linear := by
    simp only [b, kostenTaktart]
  have noBudget : zustandRestbudget u.baum eintritt sBefore = none := by
    rfl
  intro obligation
  obtain ⟨_, _, _, _, budget, _, _⟩ :=
    obligation .x86_64 u eintritt sBefore after b 0 ρ tick art
  rw [noBudget] at budget
  cases budget

end Gabbro.Core.Beobachtung
