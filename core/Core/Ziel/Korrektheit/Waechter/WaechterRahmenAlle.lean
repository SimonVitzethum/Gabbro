/-
  File:      core/Core/Ziel/Korrektheit/Waechter/WaechterRahmenAlle.lean
  Subject:   FRAME INVARIANT for the guard analysis over every ideal run of a fragment,
             including access and lifecycle instructions. No foreigners-access premise:
             the target slots of those forms are poisoned by the analysis, so their transfers
             satisfy the joined environments just like any other write.
-/
module

public import Core.Ziel.Korrektheit.Waechter.WaechterErhaltAlle
public import Core.Ast.Semantik.Runtime.Atom.Beweise.Bestimmt
public import Core.Ast.Semantik.Runtime.Faden.Beweise.Registry

@[expose] public section

namespace Gabbro.Core.Ziel.Korrektheit.WaechterAnalyse

open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Ast
open Gabbro.Core.Maschine
open Gabbro.Core.Aussenfrage
open Gabbro.Core.Katalog
open Gabbro.Core.Speicher
open Classical

/-- A context step whose plan has a still action leaves the frames produced by the form
    untouched; the lock conjunct of the older epilogue is not needed here. -/
theorem kontextEpilogRahmen (p : Fragment) (platform : Plattform)
    (s u : Ast.Semantik.Zustand) (c : Kontext) (t : Nat)
    (plan : Plan) (sperren : List (Etikett Zelle Int)) (aussen : List Ereignis)
    (v s' : Ast.Semantik.Zustand)
    (huF : ∀ c', RahmenErfuellt p.code (u.lokal c'))
    (hplan : plan.aktion.Still)
    (hfa : FuehrtAus (p.einheit platform).einrichtung t c s u plan.aktion sperren aussen v)
    (heq : s' = { v with graph := s'.graph }) :
    ∀ c', RahmenErfuellt p.code ((s'.lokal) c') := by
  obtain ⟨_, _, lokal, _, _⟩ := hfa.still_erhaelt hplan
  rw [heq]
  intro c'
  change RahmenErfuellt p.code (v.lokal c')
  rw [lokal]
  exact huF c'

/-- Every context frame satisfies the joined environments at every cut of every ideal run,
    with no premise on the instructions of the fragment. -/
theorem rahmenErfuelltAlle (p : Fragment) (platform : Plattform)
    (ρ : Maschine.I.Lauf (p.einheit platform)) (hρ : Maschine.I.Laeufe _ ρ) (t : Nat) :
    ∀ c, RahmenErfuellt p.code ((ρ.zeit.zustand t).lokal c) := by
  induction t with
  | zero =>
      rw [hρ.2.2.2.1]
      intro c
      exact startRahmen_erfuellt p platform ρ.start c
  | succ t ih =>
      cases ρ.zeit.takt t with
      | wartet label eq _ =>
          have heq := (ρ.zeit.wartet label).1
          rw [heq]
          exact ih
      | schritt label step =>
          cases step with
          | kontext hkb hber hreg haus =>
              rename_i u plan spur c w
              set s := ρ.zeit.zustand t with hs_def
              obtain ⟨b, head, ideal⟩ := hreg
              have hmem : b ∈ p.code := kopf_mem head
              have ideal' : b.ideal c s w [plan] u := ideal
              obtain ⟨_, _, _, v, hfa, _, heq⟩ := haus
              rcases Classical.em b.Privat with hpriv | hnpriv
              · obtain ⟨same, after⟩ := (b.ideal_privat hpriv c s w [plan] u).1 ideal'
                have hplanEq := (List.cons.inj same).1
                subst hplanEq
                have huF : ∀ c', RahmenErfuellt p.code (u.lokal c') := by
                  intro c'
                  rw [after]
                  show RahmenErfuellt p.code
                    (((Function.update s.lokal c
                      (b.auswerten (s.lokal c) (Ast.Semantik.Zustand.regionLive s)))) c')
                  by_cases heq2 : c' = c
                  · rw [heq2, Function.update_self]
                    exact auswerten_erfuelltAlle p.code (s.lokal c)
                      (Ast.Semantik.Zustand.regionLive s) b hmem (ih c)
                  · rw [Function.update_of_ne heq2]
                    exact ih c'
                have hplan := (b.privat_still_leer hpriv (s.lokal c)).1
                exact kontextEpilogRahmen p platform s u c t _ _ _ v _ huF hplan hfa heq
              · by_cases hzug : ∃ z, b = .zugriff z
                · obtain ⟨z, rfl⟩ := hzug
                  have idealZ : (Befehl.zugriff z).form.zugriffsschritt c s [plan] u :=
                    (zugriff_ideal_zugriffsschritt z c s w [plan] u).1 ideal'
                  rcases idealZ with hrefuse | hgrant
                  · obtain ⟨_, hpe, hU⟩ := hrefuse
                    have huF : ∀ c', RahmenErfuellt p.code (u.lokal c') := by
                      intro c'
                      rw [hU]
                      exact verweigertErhaelt p s c c' _ ih
                    have hplan : plan.aktion.Still := by
                      rw [(List.cons.inj hpe).1]
                      trivial
                    exact kontextEpilogRahmen p platform s u c t _ _ _ v _ huF hplan hfa heq
                  · obtain ⟨_, wert, _, hpe, hU⟩ := hgrant
                    have huF : ∀ c', RahmenErfuellt p.code (u.lokal c') := by
                      rw [hU]
                      exact zugriffNach_erfuellt p.code z c s wert hmem ih
                    have hplan : plan.aktion.Still :=
                      Befehl.impl_aktion_still (Befehl.zugriff z)
                        (by simpa only [Befehl.impl, Schrittform.impl, Befehl.ideal] using ideal')
                    exact kontextEpilogRahmen p platform s u c t _ _ _ v _ huF hplan hfa heq
                · by_cases hfad : ∃ f, b = .faden f
                  · obtain ⟨f, rfl⟩ := hfad
                    have idealF : (Befehl.faden f).form.faedenschritt c s [plan] u :=
                      (faden_ideal f c s w [plan] u).1 ideal'
                    rcases idealF with hrefuse | hgrant
                    · obtain ⟨_, hpe, hU⟩ := hrefuse
                      have huF : ∀ c', RahmenErfuellt p.code (u.lokal c') := by
                        intro c'
                        rw [hU]
                        exact verweigertErhaelt p s c c' _ ih
                      have hplan : plan.aktion.Still := by
                        rw [(List.cons.inj hpe).1]
                        trivial
                      exact kontextEpilogRahmen p platform s u c t _ _ _ v _ huF hplan hfa heq
                    · obtain ⟨_, hpe, hU⟩ := hgrant
                      have huF : ∀ c', RahmenErfuellt p.code (u.lokal c') := by
                        rw [hU]
                        exact faedenNach_erfuellt p.code f c s hmem ih
                      have hplan : plan.aktion.Still :=
                        Befehl.impl_aktion_still (Befehl.faden f)
                          (by simpa only [Befehl.impl, Schrittform.impl, Befehl.ideal] using ideal')
                      exact kontextEpilogRahmen p platform s u c t _ _ _ v _ huF hplan hfa heq
                  · have h1 : ∀ form, b ≠ .zugriff form := fun form eq => hzug ⟨form, eq⟩
                    have h2 : ∀ form, b ≠ .faden form := fun form eq => hfad ⟨form, eq⟩
                    have h3 : ∃ form, b = .aussen form := by
                      by_contra hc
                      push_neg at hc
                      exact hnpriv (Befehl.privat_von_kein_zugriff h1 h2 hc)
                    obtain ⟨form, rfl⟩ := h3
                    cases form with
                    | frage ziel umgebung slot operation =>
                        simp only [Befehl.ideal, Befehl.form, Schrittform.ideal,
                          AussenfrageformKlasse] at ideal'
                        rcases ideal' with ⟨_, same, refuse⟩ | ⟨_, vv, _, same, granted⟩
                        · have hpe : plan = Semantik.plan := (List.cons.inj same).1
                          have hU : u =
                              (Befehl.aussen (.frage ziel umgebung slot operation)).form.verweigert
                                c s := refuse
                          have huF : ∀ c', RahmenErfuellt p.code (u.lokal c') := by
                            intro c'
                            rw [hU]
                            exact verweigertErhaelt p s c c' _ ih
                          have hplan : plan.aktion.Still := by
                            rw [hpe]
                            trivial
                          exact kontextEpilogRahmen p platform s u c t plan _ _ v _
                            huF hplan hfa heq
                        · have hpe : plan =
                              (Befehl.aussen
                                (.frage ziel umgebung slot operation)).form.plan
                                (s.lokal c) vv := (List.cons.inj same).1
                          have hU : u = (Befehl.aussen
                              (.frage ziel umgebung slot operation)).form.zugriffNach c s vv := granted
                          have hue : (Befehl.aussen
                              (.frage ziel umgebung slot operation)).form.uebertrag
                              (s.lokal c) (Ast.Semantik.Zustand.regionLive s) vv =
                              (s.lokal c).weiter :=
                            aussenUebertrag_weiter _ _ _ _
                          have huF : ∀ c', RahmenErfuellt p.code (u.lokal c') := by
                            intro c'
                            by_cases heq2 : c' = c
                            · rw [heq2]
                              have hact : (u.lokal) c = ((s.lokal c).weiter) := by
                                rw [hU]
                                show (((Function.update s.lokal c
                                  ((Befehl.aussen
                                    (.frage ziel umgebung slot operation)).form.uebertrag
                                    (s.lokal c) (Ast.Semantik.Zustand.regionLive s) vv))) c) =
                                  ((s.lokal c).weiter)
                                rw [hue, Function.update_self]
                              rw [hact]
                              exact weiter_erfuellt p.code (s.lokal c) (ih c)
                            · have hother : (u.lokal) c' = (s.lokal) c' := by
                                rw [hU]
                                show (((Function.update s.lokal c
                                  ((Befehl.aussen
                                    (.frage ziel umgebung slot operation)).form.uebertrag
                                    (s.lokal c) (Ast.Semantik.Zustand.regionLive s) vv))) c') =
                                  (s.lokal) c'
                                rw [hue, Function.update_of_ne heq2]
                              rw [hother]
                              exact ih c'
                          have hplan : plan.aktion.Still := by
                            rw [hpe]
                            trivial
                          exact kontextEpilogRahmen p platform s u c t plan _ _ v _
                            huF hplan hfa heq
                    | verbrauche ziel =>
                        simp only [Befehl.ideal, Befehl.form, Schrittform.ideal,
                          AussenfrageformKlasse] at ideal'
                        obtain ⟨same, after⟩ := ideal'
                        have hpe : plan = Semantik.plan := (List.cons.inj same).1
                        have hU : u = (Befehl.aussen
                          (.verbrauche ziel)).form.verbraucheNach c s := after
                        have hpoisI : umgebungInt p.code ziel = none :=
                          umgebungInt_unbekannt _ _
                            (aussenVerbrauche_poisonInt _ _ hmem)
                        have hpoisT : umgebungText p.code ziel = none :=
                          umgebungText_unbekannt _ _
                            (aussenVerbrauche_poisonText _ _ hmem)
                        cases hna : s.naechsteAntwort c with
                        | none =>
                            have hUn : u = (Befehl.aussen
                                (.verbrauche ziel)).form.nach c s 0 := by
                              rw [hU]
                              conv_lhs => simp only [Schrittform.verbraucheNach, hna]
                            have huF : ∀ c', RahmenErfuellt p.code (u.lokal c') := by
                              intro c'
                              by_cases heq2 : c' = c
                              · rw [heq2]
                                have hact : (u.lokal) c = ((s.lokal c).weiter) := by
                                  rw [hUn]
                                  show (((Function.update s.lokal c
                                    ((Befehl.aussen
                                      (.verbrauche ziel)).form.uebertrag
                                      (s.lokal c) (Ast.Semantik.Zustand.regionLive s) 0))) c) =
                                    ((s.lokal c).weiter)
                                  rw [aussenUebertrag_weiter, Function.update_self]
                                rw [hact]
                                exact weiter_erfuellt p.code (s.lokal c) (ih c)
                              · have hother : (u.lokal) c' = (s.lokal) c' := by
                                  rw [hUn]
                                  show (((Function.update s.lokal c
                                    ((Befehl.aussen
                                      (.verbrauche ziel)).form.uebertrag
                                      (s.lokal c) (Ast.Semantik.Zustand.regionLive s) 0))) c') =
                                    (s.lokal) c'
                                  rw [aussenUebertrag_weiter, Function.update_of_ne heq2]
                                rw [hother]
                                exact ih c'
                            have hplan : plan.aktion.Still := by
                              rw [hpe]
                              trivial
                            exact kontextEpilogRahmen p platform s u c t plan _ _ v _
                              huF hplan hfa heq
                        | some a =>
                            by_cases hg : AntwortEreignis.gueltigBeiCommit (s.lokal c).platform a
                            · cases htr : Antwort.uebersetzt a.question a.reply with
                              | some value =>
                                  have huF : ∀ c', RahmenErfuellt p.code (u.lokal c') := by
                                    intro c'
                                    by_cases heq2 : c' = c
                                    · rw [heq2]
                                      have hact : (u.lokal) c =
                                          ((s.lokal c).schreibe ziel (some value)) := by
                                        rw [hU]
                                        conv_lhs => simp only [Schrittform.verbraucheNach,
                                          hna, hg, htr, if_true, if_false, Zustand.verbrauche,
                                          verbraucheSchreibe, Befehl.form, Befehl.operand,
                                          Function.update_self]
                                      rw [hact]
                                      exact schreibePoison_erfuellt p.code (s.lokal c) ziel _
                                        (ih c) hpoisI hpoisT
                                    · have hother : (u.lokal) c' = (s.lokal) c' := by
                                        rw [hU]
                                        exact Schrittform.verbraucheNach_andere _ c s c' heq2
                                      rw [hother]
                                      exact ih c'
                                  have hplan : plan.aktion.Still := by
                                    rw [hpe]
                                    trivial
                                  exact kontextEpilogRahmen p platform s u c t plan _ _ v _
                                    huF hplan hfa heq
                              | none =>
                                  have huF : ∀ c', RahmenErfuellt p.code (u.lokal c') := by
                                    intro c'
                                    by_cases heq2 : c' = c
                                    · rw [heq2]
                                      have hact : (u.lokal) c = ((s.lokal c).weiter) := by
                                        rw [hU]
                                        conv_lhs => simp only [Schrittform.verbraucheNach,
                                          hna, hg, htr, if_true, if_false, Zustand.verbrauche,
                                          Function.update_self]
                                      rw [hact]
                                      exact weiter_erfuellt p.code (s.lokal c) (ih c)
                                    · have hother : (u.lokal) c' = (s.lokal) c' := by
                                        rw [hU]
                                        exact Schrittform.verbraucheNach_andere _ c s c' heq2
                                      rw [hother]
                                      exact ih c'
                                  have hplan : plan.aktion.Still := by
                                    rw [hpe]
                                    trivial
                                  exact kontextEpilogRahmen p platform s u c t plan _ _ v _
                                    huF hplan hfa heq
                            · have huF : ∀ c', RahmenErfuellt p.code (u.lokal c') := by
                                intro c'
                                by_cases heq2 : c' = c
                                · rw [heq2]
                                  have hact : (u.lokal) c =
                                      ((s.lokal c).halt Abschluss.ungueltigerWert) := by
                                    rw [hU]
                                    conv_lhs => simp only [Schrittform.verbraucheNach,
                                      hna, hg, if_true, if_false, Function.update_self]
                                  rw [hact]
                                  exact halt_erfuellt p.code (s.lokal c) _ (ih c)
                                · have hother : (u.lokal) c' = (s.lokal) c' := by
                                    rw [hU]
                                    exact Schrittform.verbraucheNach_andere _ c s c' heq2
                                  rw [hother]
                                  exact ih c'
                              have hplan : plan.aktion.Still := by
                                rw [hpe]
                                trivial
                              exact kontextEpilogRahmen p platform s u c t plan _ _ v _
                                huF hplan hfa heq
          | antwort _ h =>
              obtain ⟨_, _, _, heqst⟩ := h
              rw [heqst]
              exact ih
          | interrupt _ h =>
              obtain ⟨_, _, _, _, _, _, _, _, _, _, heqst⟩ := h
              rw [heqst]
              exact ih
          | iommu _ =>
              exact (Bool.false_ne_true (by assumption)).elim
          | absturz h =>
              obtain ⟨_, hst⟩ := AbsturzSchritt.genau h
              rw [hst]
              intro c
              exact absturzRahmen_erfuellt p platform _ _ _ c

end Gabbro.Core.Ziel.Korrektheit.WaechterAnalyse
