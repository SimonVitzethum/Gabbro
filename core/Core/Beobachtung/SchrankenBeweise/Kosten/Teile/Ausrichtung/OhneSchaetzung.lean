module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RufProfil
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Vorwaerts.VorwaertsZeilen
import Core.Ast.LowLevel.Proofs.EnvironmentSatisfiability
import Core.Sicherheit.Praefix
import Core.Sicherheit.Laufkonstruktion

public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The raw row obligations for jumps and calls quantify over a unit without
    a main function. Its loader can skip a definition and attempt dispatch,
    even though no finite estimate supplies a budget for either tick. -/
theorem restZeilen_ohneSchaetzung_falsch : ¬ vorwaertsZeilenPflicht ∧ ¬ rufZeilenPflicht := by
  let f : Identifier := keywordName 'f' [] (by decide) (fun _ mem => (List.not_mem_nil mem).elim)
  let u : UnitMitSchranken := ⟨⟨[], .step
    (.function f (directName_of_singleton rfl) [] none
      (fun _ mem => (List.not_mem_nil mem).elim) none (.braces .done)
      List.nodup_nil (fun h => nomatch h) none)
    .done⟩, Schrankendeklaration.leer⟩
  let E := einheitMitSchranken .x86_64 u
  let H := Hosted.umgebung []
  let hw := Hosted.hardware []
  have hardware : Hardware E.katalog H := Hosted.erlaubt []
  obtain ⟨s, zul⟩ := zulStart_erfuellbar hardware Sicherheit.Laufkonstruktion.bild_gueltig
  obtain ⟨k, assigned⟩ := zul.2.2.1 0 (Nat.zero_lt_succ _)
  have kZero : k = 0 := Nat.lt_one_iff.mp (zul.2.2.2.1 0 k assigned).2
  subst k
  let before := (I.startzustand E s).2
  have dispatch : (before.kerne 0).laeuft = some eintritt := by
    change (if some 0 = s.assignment 0 then some eintritt else none) = some eintritt
    rw [assigned, if_pos rfl]
  let event : SchrittWahl PUnit × SchrittSpur Zelle Int := (.kontext eintritt (), ⟨[], []⟩)
  have step (t : Nat) (b : Befehl) (v : Zustand)
      (normal : (hw.angebot t).crash = false) (ready : KannSchreiten hw t eintritt v)
      (head : E.system.kopf v eintritt = some b) (priv : b.klasse = .lokal ∨ b.klasse = .ruf) :
      Lauffolge E hw t (some v) event (some (b.nach eintritt v)) := by
    have localInstruction : b.Privat := priv.elim Or.inl (Or.inr ∘ Or.inl)
    have executed := b.vollzug E.einrichtung t eintritt v localInstruction
    rw [b.maschinennach_lokal_ruf priv] at executed
    exact .schritt (.kontext normal ready
      ⟨b, head, (b.impl_privat localInstruction eintritt v () [_] (b.nach eintritt v)).2 ⟨rfl, rfl⟩⟩
      executed)
  let header := Befehl.definiere f [] none 0 3 false [] none
  let call := Befehl.starte mainName
  let middle := header.nach eintritt before
  let after := call.nach eintritt middle
  have first := step 0 header before rfl ⟨0, rfl, dispatch, rfl⟩ rfl (Or.inl rfl)
  have second := step 1 call middle rfl ⟨0, rfl, dispatch, rfl⟩ rfl (Or.inr rfl)
  obtain ⟨rest, initial⟩ := Zeitlauf.existiert (fun t => Lauffolge E hw (t + 1 + 1)) (some after)
  let afterHeader := Sicherheit.voran (schritt := fun t => Lauffolge E hw (t + 1))
    rest (some middle) event (initial.symm ▸ second)
  let zeit := Sicherheit.voran afterHeader (some before) event first
  let ρ : Lauf E := ⟨s, hw, zeit⟩
  have headerTick : KostenEigentakt ρ 0 eintritt before middle header :=
    ⟨rfl, rfl, ⟨⟨[], []⟩, rfl⟩, rfl⟩
  have callTick : KostenEigentakt ρ 1 eintritt middle after call :=
    ⟨rfl, initial, ⟨⟨[], []⟩, rfl⟩, rfl⟩
  have noHeader : zustandRestbudget u.baum eintritt before = none := rfl
  have noCall : zustandRestbudget u.baum eintritt middle = none := rfl
  constructor
  · intro obligation
    obtain ⟨_, _, _, _, budget, _, _⟩ :=
      obligation .x86_64 u eintritt before middle header 0 ρ headerTick rfl
    rw [noHeader] at budget
    cases budget
  · intro obligation
    obtain ⟨_, _, _, _, _, budget, _⟩ :=
      obligation .x86_64 u eintritt middle after call 1 ρ callTick rfl
    rw [noCall] at budget
    cases budget

end Gabbro.Core.Beobachtung
