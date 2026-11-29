module

public import Core.Beobachtung.SchrankenBeweise.Bindung
public import Core.Ast.Semantik.Runtime.Walk
public import Core.Beobachtung.SchrankenBeweise.Kosten.FensterSchritt
import Core.Ast.LowLevel.Proofs.EnvironmentSatisfiability
import Core.Annahme.HostedLauf
import Core.Sicherheit.Laufkonstruktion
import Core.Sicherheit.Praefix

public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast
open Ast.Semantik Maschine Katalog Annahme

/-- Loading and restart both enter the initial source scope at instruction zero. -/
theorem EintrittSegmentAussage.startRahmen_typisiert {P : Plattform} {u : UnitMitSchranken}
    {h : Katalog.Umgebung} {ρ : Lauf (einheitMitSchranken P u)} {a b : Nat} {s : Zustand}
    (segment : EintrittSegmentAussage P u ρ a b)
    (run : Laeufe (einheitMitSchranken P u) h ρ)
    (cut : ρ.zeit.zustand a = some s) :
    (s.lokal eintritt).Aktiv ∧ (s.lokal eintritt).pc = 0 ∧
      (s.lokal eintritt).traegt leereUmgebung := by
  obtain ⟨_, _, _, boot⟩ := segment.startRahmen run cut
  rw [boot]
  refine ⟨⟨rfl, rfl⟩, rfl, ?_⟩
  intro _ localRef
  cases localRef

private def schemaUnit (name : Identifier) : Ast.Unit :=
  ⟨[recordBinding name []], .step
    (.function mainName mainName_direct [] none
      (fun _ mem => (List.not_mem_nil mem).elim) none (.braces .done)
      List.nodup_nil (fun h => nomatch h) none)
    (.step (.record false name [] (fun _ mem => (List.not_mem_nil mem).elim) List.nodup_nil) .done)⟩

private def schemaCode (name : Identifier) : List Befehl :=
  [.definiere mainName [] none 0 3 false [] none, .blockEnde 0, .rueckVoid,
    .definiereRecord name.val [] [], .starte mainName, .ende]

private theorem schemaUnit_akzeptiert (name : Identifier) :
    Akzeptiert (elaborieren .x86_64 (category := .unit) (schemaUnit name)) := by
  let p := fragment .unit (schemaUnit name)
  have code : p.code = schemaCode name := rfl
  have privat : ∀ b ∈ p.code, b.Privat := by
    intro b mem
    rw [code] at mem
    simp only [schemaCode, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with same | same | same | same | same | same <;> cases same
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
  have guard : ∀ b ∈ p.code, ∀ frame, b.guard frame = none := by
    intro b mem
    rw [code] at mem
    simp only [schemaCode, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with same | same | same | same | same | same <;> cases same <;> intro _ <;> rfl
  exact p.akzeptiert_ohne_bedarf .x86_64 rfl privat guard

/-- The final loader instruction is emitted in the declaration scope. Its live
    frame has lost that scope: dispatch clears the locals before saving the
    loader continuation, and return restores the empty locals. -/
theorem laderUmgebung_nichtErhalten (name : Identifier) :
    ∃ (tree : Ast.Unit) (ρ : Lauf (elaborieren .x86_64 (category := .unit) tree))
      (s : Zustand),
      let E := elaborieren .x86_64 (category := .unit) tree
      Akzeptiert E ∧ Laeufe E (Hosted.umgebung []) ρ ∧
      ρ.zeit.zustand 5 = some s ∧
      kopf (programm tree).code s eintritt = some .ende ∧
      ¬ ∃ env : Ast.Umgebung tree.1, (s.lokal eintritt).traegt env := by
  let tree := schemaUnit name
  let p := fragment .unit tree
  let E := p.einheit .x86_64
  let H := Hosted.umgebung []
  let hw := Hosted.hardware []
  have hardware : Hardware E.katalog H := Hosted.erlaubt []
  obtain ⟨a, zul⟩ := zulStart_erfuellbar hardware Sicherheit.Laufkonstruktion.bild_gueltig
  obtain ⟨k, assigned⟩ := zul.2.2.1 0 (Nat.zero_lt_succ _)
  have kZero : k = 0 := Nat.lt_one_iff.mp (zul.2.2.2.1 0 k assigned).2
  subst k
  let initial := (I.startzustand E a).2
  have loaded : E.laden a (H.lade E.bild) = some initial := by
    rw [p.laden_ideal .x86_64 .leer hardware zul]
    rfl
  have dispatch : (initial.kerne 0).laeuft = some eintritt := by
    change (if some 0 = a.assignment 0 then some eintritt else none) = some eintritt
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
  let defineMain := Befehl.definiere mainName [] none 0 3 false [] none
  let defineRecord := Befehl.definiereRecord name.val [] []
  let declared := defineMain.nach eintritt initial
  let withSchema := defineRecord.nach eintritt declared
  let body := (Befehl.starte mainName).nach eintritt withSchema
  let returning := (Befehl.blockEnde 0).nach eintritt body
  let returned := Befehl.rueckVoid.nach eintritt returning
  have first := step 0 defineMain initial rfl ⟨0, rfl, dispatch, rfl⟩ rfl (Or.inl rfl)
  have second := step 1 defineRecord declared rfl ⟨0, rfl, dispatch, rfl⟩ rfl (Or.inl rfl)
  have third := step 2 (.starte mainName) withSchema rfl ⟨0, rfl, dispatch, rfl⟩ rfl (Or.inr rfl)
  have fourth := step 3 (.blockEnde 0) body rfl ⟨0, rfl, dispatch, rfl⟩ rfl (Or.inl rfl)
  have fifth := step 4 .rueckVoid returning rfl ⟨0, rfl, dispatch, rfl⟩ rfl (Or.inl rfl)
  obtain ⟨rest, last⟩ := Zeitlauf.existiert (fun t => Lauffolge E hw (t + 1 + 1 + 1 + 1 + 1))
    (some returned)
  let afterReturn := Sicherheit.voran (schritt := fun t => Lauffolge E hw (t + 1 + 1 + 1 + 1))
    rest (some returning) event (last.symm ▸ fifth)
  let afterBody := Sicherheit.voran (schritt := fun t => Lauffolge E hw (t + 1 + 1 + 1))
    afterReturn (some body) event fourth
  let afterCall := Sicherheit.voran (schritt := fun t => Lauffolge E hw (t + 1 + 1))
    afterBody (some withSchema) event third
  let afterRecord := Sicherheit.voran (schritt := fun t => Lauffolge E hw (t + 1))
    afterCall (some declared) event second
  let zeit := Sicherheit.voran afterRecord (some initial) event first
  let ρ : Lauf E := ⟨a, hw, zeit⟩
  refine ⟨tree, ρ, returned, schemaUnit_akzeptiert name,
    ⟨hardware, Hosted.konform [], zul, loaded.symm, rfl⟩, last, rfl, ?_⟩
  rintro ⟨env, typed⟩
  have slot := typed (Local.here (binding := recordBinding name []))
  have empty : (returned.lokal eintritt).lokale = [] := rfl
  rw [empty] at slot
  cases slot

end Gabbro.Core.Beobachtung
