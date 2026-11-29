module

public import Core.Beobachtung.Fluss.Beschriftung.Einheit

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Ast.Semantik Katalog Maschine

/-- A view that keeps the raw frame journal cannot represent a release cut. -/
theorem quellTypRahmensicht_widerlegt :
    ¬ ∀ (p : Fragment) (platform : Plattform) (c : Kontext) (frame : Rahmen),
      p.hatGeheimeLokale = true →
      ((p.einheit platform).fluss.lokal c).lesen frame ⟨0, Nat.zero_lt_one⟩ =
        frame.sicht p.quellBeschriftung := by
  intro rawView
  let name : Ast.Identifier :=
    Ast.keywordName 'x' [] (by decide) (fun _ member => (List.not_mem_nil member).elim)
  let scope : Ast.Scope := [⟨name, .int 0 1, false, false, true⟩]
  let projection : Ast.ReleaseProjektion :=
    ⟨name, (Ast.directName_of_singleton (name := name) (c := 'x') rfl).1, (0, 1), (0, 0), .lit 0⟩
  let p := (releaseFragment 0 0 true projection).mitGrenzen scope scope
  let frame := Rahmen.start scope
  have equal := congrArg (fun r : Rahmen => r.ausgaben.length)
    (rawView p .x86_64 eintritt frame rfl)
  change 1 = 0 at equal
  exact Nat.succ_ne_zero _ equal

def Fragment.FreigabeRahmenTransfer (p : Fragment) : Prop :=
  ∀ pc f, p.code[pc]? = some f →
    ∀ (left right : Rahmen) (live : Nat → Bool), left.pc = pc →
      p.rahmenSicht p.quellBeschriftung left = p.rahmenSicht p.quellBeschriftung right →
      p.rahmenSicht p.quellBeschriftung (f.auswerten left live) =
        p.rahmenSicht p.quellBeschriftung (f.auswerten right live)

private theorem journal_sicht (p : Fragment) (platform : Plattform) (c : Kontext)
    (before after : Zustand) :
    AusgabeSicht (p.einheit platform) c before after =
      (AusgabeZuwachs (p.einheit platform) c before after).map p.journalSicht := by
  unfold AusgabeSicht
  have allVisible (xs : List (Ausgabe Int)) :
      xs.filter (Ausgabe.niedrig (p.einheit platform).etiketten) = xs := by
    apply List.filter_eq_self.mpr
    intro event _
    cases event
    · exact oeffentlich_leer
    · rfl
  rw [allVisible]
  change (AusgabeZuwachs (p.einheit platform) c before after).map
    (Ausgabe.projizieren (p.einheit platform).fluss.freigabe) = _
  rfl

private theorem journal_tail {p : Fragment} {left right : Rahmen}
    (usesRelease : p.code.any Befehl.istFreigabe = true)
    (same : p.rahmenSicht p.quellBeschriftung left = p.rahmenSicht p.quellBeschriftung right) :
    ((p.flussdaten.ausgaben left).map p.journalSicht) =
      ((p.flussdaten.ausgaben right).map p.journalSicht) := by
  have visible := congrArg (fun r : Rahmen => r.ausgaben.tail) same
  simpa only [Fragment.rahmenSicht, usesRelease, if_true, Fragment.freigabeSicht,
    List.tail_cons, Fragment.flussdaten] using visible

/-- Release-aware public-state transfer suffices for the existing labelled-flow rule. -/
theorem Fragment.freigabeFluss (p : Fragment) (platform : Plattform)
    (rein : ∀ f ∈ p.code, f.Privat)
    (secrets : p.hatGeheimeLokale = true)
    (usesRelease : p.code.any Befehl.istFreigabe = true)
    (transfer : Fragment.FreigabeRahmenTransfer p) :
    FlussLokal (p.einheit platform) := by
  constructor
  · intro s₁ s₂ gleich
    have regionen : s₁.regions = s₂.regions := congrArg (fun proj => proj.2.2.1) gleich
    have kanaele : p.oeffentlicheKanaele s₁ = p.oeffentlicheKanaele s₂ :=
      congrArg (fun view => view.2.1) (congrArg (fun proj => proj.2.2.2.2) gleich)
    refine ⟨?_, fun _ => rfl, fun _ => rfl, ?_, rfl, fun _ => rfl⟩
    · intro c _ _
      simp only [I.startzustand, Fragment.einheit, startdaten, Zustand.start, regionen, kanaele]
    · simp only [I.startzustand, Fragment.einheit, startdaten, Zustand.start, regionen]
  · intro f
    constructor
    · intro c v w plan u step
      have frameOnly := rein f (kopf_mem (code := p.code) step.1)
      obtain ⟨_, rfl⟩ := (f.ideal_privat frameOnly c v w [plan] u).1 step.2
      refine ⟨ausgabeLokal_rahmen p _ rfl rfl f rfl (fun _ => oeffentlich_leer) c v frameOnly,
        fun privateControl => ?_⟩
      exact (Bool.false_ne_true privateControl.symm).elim
    · intro _ c v₁ w₁ plan₁ u₁ v₂ w₂ plan₂ u₂ gleich links rechts
      have frameOnly : f.Privat := rein f (kopf_mem (code := p.code) links.1)
      have first := (f.ideal_privat frameOnly c v₁ w₁ [plan₁] u₁).1 links.2
      have second := (f.ideal_privat frameOnly c v₂ w₂ [plan₂] u₂).1 rechts.2
      obtain ⟨lokale, ende, initial, rechte, leihen, antwort⟩ := gleich
      have seen (d : Kontext) :
          p.rahmenSicht p.quellBeschriftung (v₁.lokal d) =
            p.rahmenSicht p.quellBeschriftung (v₂.lokal d) := by
        simpa only [Fragment.einheit, Fragment.flussdaten, secrets, if_true] using
          (lokale d ⟨0, Nat.zero_lt_one⟩ rfl)
      have region : Zustand.regionLive v₁ = Zustand.regionLive v₂ := by
        funext slot
        simp only [Zustand.regionLive, rechte, leihen]
      have pc := kopf_code (code := p.code) links.1
      have post :
          p.rahmenSicht p.quellBeschriftung ((f.nach c v₁).lokal c) =
            p.rahmenSicht p.quellBeschriftung ((f.nach c v₂).lokal c) := by
        simp only [Befehl.nach, Function.update_self, region]
        exact transfer _ f pc _ _ _ rfl (seen c)
      rw [(List.cons.inj first.1).1, (List.cons.inj second.1).1, first.2, second.2]
      refine ⟨⟨?_, ende, initial, rechte, leihen, antwort⟩, ?_, ?_⟩
      · intro d _ _
        simp only [Fragment.einheit, Fragment.flussdaten, secrets, if_true]
        by_cases here : d = c
        · subst d
          exact post
        · simp only [Befehl.nach, Function.update_of_ne here]
          exact seen d
      · rw [f.plan_privat_unabhaengig frameOnly _ _ _]
      · have before := journal_tail usesRelease (seen c)
        have after := journal_tail usesRelease post
        have grew₁ := (ausgabeLokal_rahmen p (p.einheit platform) rfl rfl f rfl
          (fun _ => oeffentlich_leer) c v₁ frameOnly).1
        have grew₂ := (ausgabeLokal_rahmen p (p.einheit platform) rfl rfl f rfl
          (fun _ => oeffentlich_leer) c v₂ frameOnly).1
        change (p.einheit platform).fluss.ausgaben ((f.nach c v₁).lokal c) = _ at grew₁
        change (p.einheit platform).fluss.ausgaben ((f.nach c v₂).lokal c) = _ at grew₂
        change ((p.einheit platform).fluss.ausgaben ((f.nach c v₁).lokal c)).map p.journalSicht =
          ((p.einheit platform).fluss.ausgaben ((f.nach c v₂).lokal c)).map p.journalSicht at after
        rw [grew₁, grew₂, List.map_append, List.map_append] at after
        change ((p.einheit platform).fluss.ausgaben (v₁.lokal c)).map p.journalSicht =
          ((p.einheit platform).fluss.ausgaben (v₂.lokal c)).map p.journalSicht at before
        rw [before] at after
        rw [journal_sicht, journal_sicht]
        exact (List.append_right_inj _).mp after

end Gabbro.Core.Beobachtung
