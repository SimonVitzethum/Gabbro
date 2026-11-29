/-
  File:      core/Core/Ziel/Korrektheit/Waechter/UebertragAlle.lean
  Subject:   FRAME PRESERVATION through the transfers of access and lifecycle forms, without
             a foreigners-access premise. Their target slots are poisoned by the analysis, so
             binding any read value into them is harmless; the other forms advance or halt.
-/
module

public import Core.Ziel.Korrektheit.Waechter.WaechterRahmen

@[expose] public section

namespace Gabbro.Core.Ziel.Korrektheit.WaechterAnalyse

open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Ast
open Gabbro.Core.Maschine
open Gabbro.Core.Aussenfrage

/-- Binding a value read from memory poisons its target slot: either the value is written
    there (the slot is top) or the frame halts (which keeps every lookup). -/
theorem bindeGelesen_erfuellt (code : List Befehl) (frame : Rahmen) (ziel : Nat)
    (typ : Ty .value) (gelesen : Int) (h : RahmenErfuellt code frame)
    (hI : umgebungInt code ziel = none) (hT : umgebungText code ziel = none) :
    RahmenErfuellt code (frame.bindeGelesen ziel typ gelesen) := by
  unfold Rahmen.bindeGelesen
  split
  · exact schreibePoison_erfuellt code frame ziel _ h hI hT
  · exact halt_erfuellt code frame _ h

/-- The target slot of an access instruction present in the code has a top lookup. -/
theorem zugriffZiel_poison (code : List Befehl) (z : Zugriffsform) (slot : Nat)
    (hslot : slot ∈ z.zielSlots) (hmem : Befehl.zugriff z ∈ code) :
    umgebungInt code slot = none ∧ umgebungText code slot = none := by
  have hbI : beitragInt (Befehl.zugriff z) slot = some .unbekannt := by
    simp only [beitragInt, schreibtTemp, hslot, if_true]
  have hbT : beitragText (Befehl.zugriff z) slot = some .unbekannt := by
    simp only [beitragText, schreibtTemp, hslot, if_true]
  exact ⟨umgebungInt_unbekannt _ _ (unbekanntInt_mem _ _ _ hbI hmem),
    umgebungText_unbekannt _ _ (unbekanntText_mem _ _ _ hbT hmem)⟩

/-- The target slot of a lifecycle instruction present in the code has a top lookup. -/
theorem fadenZiel_poison (code : List Befehl) (f : Fadenform) (slot : Nat)
    (hslot : slot ∈ f.zielSlots) (hmem : Befehl.faden f ∈ code) :
    umgebungInt code slot = none ∧ umgebungText code slot = none := by
  have hbI : beitragInt (Befehl.faden f) slot = some .unbekannt := by
    simp only [beitragInt, schreibtTemp, hslot, if_true]
  have hbT : beitragText (Befehl.faden f) slot = some .unbekannt := by
    simp only [beitragText, schreibtTemp, hslot, if_true]
  exact ⟨umgebungInt_unbekannt _ _ (unbekanntInt_mem _ _ _ hbI hmem),
    umgebungText_unbekannt _ _ (unbekanntText_mem _ _ _ hbT hmem)⟩

/-- Every transfer of an access instruction preserves the joined environments. -/
theorem zugriffUebertrag_erfuellt (code : List Befehl) (z : Zugriffsform) (frame : Rahmen)
    (gelesen : Int) (hmem : Befehl.zugriff z ∈ code) (h : RahmenErfuellt code frame) :
    RahmenErfuellt code (z.uebertrag frame gelesen) := by
  cases z with
  | lade ziel region index typ modus =>
      have hp := zugriffZiel_poison code (.lade ziel region index typ modus) ziel
        (by simp only [Zugriffsform.zielSlots, List.mem_cons, eq_self_iff_true, true_or]) hmem
      exact bindeGelesen_erfuellt code frame ziel typ gelesen h hp.1 hp.2
  | speichere region index quelle modus =>
      exact weiter_erfuellt code frame h
  | tausche ziel region index quelle typ modus =>
      have hp := zugriffZiel_poison code (.tausche ziel region index quelle typ modus) ziel
        (by simp only [Zugriffsform.zielSlots, List.mem_cons, eq_self_iff_true, true_or]) hmem
      exact bindeGelesen_erfuellt code frame ziel typ gelesen h hp.1 hp.2
  | vergleicheTausche ziel region index erwartet neu typ modus =>
      have hp := zugriffZiel_poison code (.vergleicheTausche ziel region index erwartet neu typ modus)
        ziel (by simp only [Zugriffsform.zielSlots, List.mem_cons, eq_self_iff_true, true_or]) hmem
      exact bindeGelesen_erfuellt code frame ziel typ gelesen h hp.1 hp.2
  | holeUndAddiere ziel region index betrag typ modus =>
      have hp := zugriffZiel_poison code (.holeUndAddiere ziel region index betrag typ modus) ziel
        (by simp only [Zugriffsform.zielSlots, List.mem_cons, eq_self_iff_true, true_or]) hmem
      exact bindeGelesen_erfuellt code frame ziel typ gelesen h hp.1 hp.2
  | erwarte ziel region index erwartet typ modus =>
      by_cases hgl : gelesen = erwartet
      · simp only [Zugriffsform.uebertrag]
        rw [if_pos hgl]
        have hp := zugriffZiel_poison code (.erwarte ziel region index erwartet typ modus) ziel
          (by simp only [Zugriffsform.zielSlots, List.mem_cons, eq_self_iff_true, true_or]) hmem
        exact bindeGelesen_erfuellt code frame ziel typ gelesen h hp.1 hp.2
      · simp only [Zugriffsform.uebertrag, hgl, if_false]
        exact h
  | veroeffentliche region index quelle modus =>
      exact weiter_erfuellt code frame h
  | zaun modus =>
      exact weiter_erfuellt code frame h

/-- Every transfer of a lifecycle instruction preserves the joined environments. -/
theorem fadenUebertrag_erfuellt (code : List Befehl) (f : Fadenform) (frame : Rahmen)
    (v : Int) (hmem : Befehl.faden f ∈ code) (h : RahmenErfuellt code frame) :
    RahmenErfuellt code (f.uebertrag frame v) := by
  cases f with
  | starte ziel eintritt typ uebergabe =>
      have hp := fadenZiel_poison code (.starte ziel eintritt typ uebergabe) ziel
        (by simp only [Fadenform.zielSlots, List.mem_cons, eq_self_iff_true, true_or]) hmem
      exact bindeGelesen_erfuellt code frame ziel typ v h hp.1 hp.2
  | beende quelle =>
      exact halt_erfuellt code frame .fertig h
  | verbinde ziel kind typ =>
      have hp := fadenZiel_poison code (.verbinde ziel kind typ) ziel
        (by simp only [Fadenform.zielSlots, List.mem_cons, eq_self_iff_true, true_or]) hmem
      exact bindeGelesen_erfuellt code frame ziel typ v h hp.1 hp.2
  | wechsle kern kind =>
      exact weiter_erfuellt code frame h
  | kernStart kern kind =>
      exact weiter_erfuellt code frame h

/-- The state after an access step keeps the invariant on every frame: the acting frame goes
    through the access transfer, every other frame is untouched. -/
theorem zugriffNach_erfuellt (code : List Befehl) (z : Zugriffsform) (c : Kontext)
    (s : Zustand) (v : Int) (hmem : Befehl.zugriff z ∈ code)
    (h : ∀ c', RahmenErfuellt code (s.lokal c')) :
    ∀ c', RahmenErfuellt code ((Schrittform.zugriffNach (Befehl.zugriff z).form c s v).lokal c') := by
  intro c'
  change RahmenErfuellt code
    (((Function.update s.lokal c
      ((Befehl.zugriff z).form.uebertrag (s.lokal c) s.regionLive v)) c'))
  by_cases hc : c' = c
  · rw [hc, Function.update_self]
    change RahmenErfuellt code (z.uebertrag (s.lokal c) v)
    exact zugriffUebertrag_erfuellt code z (s.lokal c) v hmem (h c)
  · rw [Function.update_of_ne hc]
    exact h c'

/-- The state after a lifecycle step keeps the invariant on every frame: the acting frame goes
    through the lifecycle transfer, a started thread gets an empty frame, all others are untouched. -/
theorem faedenNach_erfuellt (code : List Befehl) (f : Fadenform) (c : Kontext)
    (s : Zustand) (hmem : Befehl.faden f ∈ code)
    (h : ∀ c', RahmenErfuellt code (s.lokal c')) :
    ∀ c', RahmenErfuellt code ((Schrittform.faedenNach (Befehl.faden f).form c s).lokal c') := by
  cases f with
  | starte ziel eintritt typ uebergabe =>
      intro c'
      by_cases hc : c' = c
      · rw [hc]
        change RahmenErfuellt code
          (((Function.update s.lokal c
             ((Befehl.faden (.starte ziel eintritt typ uebergabe)).form.uebertrag
               (s.lokal c) s.regionLive (s.naechsterFaden : Int))) c))
        rw [Function.update_self]
        change RahmenErfuellt code
          ((.starte ziel eintritt typ uebergabe : Fadenform).uebertrag (s.lokal c) (s.naechsterFaden : Int))
        exact fadenUebertrag_erfuellt code (.starte ziel eintritt typ uebergabe) (s.lokal c)
          (s.naechsterFaden : Int) hmem (h c)
      · by_cases hcf : c' = .faden s.naechsterFaden
        · rw [hcf]
          change RahmenErfuellt code
            ({ ((s.lokal c).kindRahmen eintritt) with fortsetzungen := [] } : Rahmen)
          apply rahmenLeer_erfuellt <;> rfl
        · rw [Function.update_of_ne hcf, Function.update_of_ne hc]
          exact h c'
  | beende quelle =>
      intro c'
      by_cases hc : c' = c
      · rw [hc]
        change RahmenErfuellt code
          (((Function.update s.lokal c
             ((Befehl.faden (.beende quelle)).form.uebertrag (s.lokal c) s.regionLive 0)) c))
        rw [Function.update_self]
        change RahmenErfuellt code ((.beende quelle : Fadenform).uebertrag (s.lokal c) 0)
        exact fadenUebertrag_erfuellt code (.beende quelle) (s.lokal c) 0 hmem (h c)
      · rw [Function.update_of_ne hc]
        exact h c'
  | verbinde ziel kind typ =>
      intro c'
      let kindNr := (Fadenform.operand (.verbinde ziel kind typ) (s.lokal c)).kind
      cases hst : s.status (.faden kindNr) with
      | ruht =>
          change RahmenErfuellt code (s.lokal c')
          exact h c'
      | laeuft =>
          change RahmenErfuellt code (s.lokal c')
          exact h c'
      | beendet ende =>
          cases ende with
          | wert w =>
              by_cases hc : c' = c
              · rw [hc]
                change RahmenErfuellt code
                  (((Function.update s.lokal c
                     ((Befehl.faden (.verbinde ziel kind typ)).form.uebertrag (s.lokal c) s.regionLive w)) c))
                rw [Function.update_self]
                change RahmenErfuellt code ((.verbinde ziel kind typ : Fadenform).uebertrag (s.lokal c) w)
                exact fadenUebertrag_erfuellt code (.verbinde ziel kind typ) (s.lokal c) w hmem (h c)
              · rw [Function.update_of_ne hc]
                exact h c'
          | grund gr =>
              by_cases hc : c' = c
              · rw [hc]
                change RahmenErfuellt code ((s.lokal c).halt .ungueltigerWert)
                exact halt_erfuellt code (s.lokal c) _ (h c)
              · rw [Function.update_of_ne hc]
                exact h c'
  | wechsle kern kind =>
      intro c'
      by_cases hc : c' = c
      · rw [hc]
        change RahmenErfuellt code
          (((Function.update s.lokal c
             ((Befehl.faden (.wechsle kern kind)).form.uebertrag (s.lokal c) s.regionLive 0)) c))
        rw [Function.update_self]
        change RahmenErfuellt code ((.wechsle kern kind : Fadenform).uebertrag (s.lokal c) 0)
        exact fadenUebertrag_erfuellt code (.wechsle kern kind) (s.lokal c) 0 hmem (h c)
      · rw [Function.update_of_ne hc]
        exact h c'
  | kernStart kern kind =>
      intro c'
      by_cases hc : c' = c
      · rw [hc]
        change RahmenErfuellt code
          (((Function.update s.lokal c
             ((Befehl.faden (.kernStart kern kind)).form.uebertrag (s.lokal c) s.regionLive 0)) c))
        rw [Function.update_self]
        change RahmenErfuellt code ((.kernStart kern kind : Fadenform).uebertrag (s.lokal c) 0)
        exact fadenUebertrag_erfuellt code (.kernStart kern kind) (s.lokal c) 0 hmem (h c)
      · rw [Function.update_of_ne hc]
        exact h c'

end Gabbro.Core.Ziel.Korrektheit.WaechterAnalyse
