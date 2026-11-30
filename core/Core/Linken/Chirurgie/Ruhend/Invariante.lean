module

public import Core.Linken.Chirurgie.Takt

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- The fresh entry frame of a context: the loader frame of its own body, positioned at the
    context's declared entry. This is the frame the boot path installs on a resting context. -/
def Eintrittsframe (frag : Fragment) (platform : Plattform) (c : Kontext) : Rahmen :=
  { Rahmen.start frag.eingang with
    platform := platform
    pc := (frag.eintritte c).getD 0 }

/-- Every resting context carries its declared entry position, no answer and no stop reason.
    A restart rebuilds the same three values (its loader default differs only in the platform
    field, which no entry claim observes). -/
def RuhendTraegtEintritt (frag : Fragment) (platform : Plattform)
    (ρ : I.Lauf (frag.einheit platform)) : Prop :=
  ∀ j c, (ρ.zeit.zustand j).status c = .ruht →
    let r := (ρ.zeit.zustand j).lokal c
    r.pc = (frag.eintritte c).getD 0 ∧ r.rueckgabe = none ∧ r.stopp = none

/-- The boot part of the invariant: every resting context carries its declared entry frame. -/
theorem eintrittsframe_bei_start (frag : Fragment) (platform : Plattform)
    (a : AussenStart) {c : Kontext}
    (hruht : (I.startzustand (frag.einheit platform) a).2.status c = .ruht) :
    (I.startzustand (frag.einheit platform) a).2.lokal c = Eintrittsframe frag platform c := by
  by_cases hce : c = eintritt
  · subst c
    simp only [I.startzustand, Zustand.start, Fragment.einheit, startdaten, if_true] at hruht
    cases hruht
  · simp only [I.startzustand, Zustand.start, Fragment.einheit, startdaten, hce, if_false,
      Eintrittsframe, Rahmen.start]

/-- A restart rebuilds the entry position, answer and stop reason of every resting context. -/
theorem eintrittsdaten_nach_absturz (frag : Fragment) (platform : Plattform)
    (ρ : I.Lauf (frag.einheit platform)) (j : Nat) (s' : Zustand)
    (step : AbsturzSchritt (frag.einheit platform).einrichtung.persistenzRegion
      (frag.einheit platform).einrichtung.wiederanlauf
      (frag.einheit platform).katalog ρ.hw j (ρ.zeit.zustand j) absturzSpur s')
    {c : Kontext} (hruht : s'.status c = .ruht) :
    (s'.lokal c).pc = (frag.eintritte c).getD 0 ∧
    (s'.lokal c).rueckgabe = none ∧ (s'.lokal c).stopp = none := by
  rw [step.genau.2] at hruht ⊢
  by_cases hce : c = eintritt
  · subst c
    simp only [Fragment.einheit, einrichtung, Zustand.wiederanlauf, Zustand.start, startdaten,
      if_true] at hruht
    cases hruht
  · simp only [Fragment.einheit, einrichtung, Zustand.wiederanlauf, Zustand.start, startdaten,
      hce, if_false, Rahmen.start]
    trivial

/-- The invariant holds at every cut of a private linked run. A private step of the acting
    context cannot turn it to rest; a wake keeps the frame; an answer, a pause and an IOMMU step
    keep both status and frame; a restart rebuilds them. -/
theorem ruhendTraegtEintritt (plan : Bauplan) (frag : Fragment)
    (hlink : linke plan = some frag)
    (hpriv : ∀ b ∈ (verknuepfteFragmente plan).code, b.Privat)
    (ρ : I.Lauf (frag.einheit plan.plattform)) (hρ : I.Laeufe _ ρ) :
    RuhendTraegtEintritt frag plan.plattform ρ := by
  obtain ⟨_, hfrag⟩ := linke_eq_some hlink
  subst hfrag
  intro j
  induction j with
  | zero =>
      intro c hc
      rw [hρ.2.2.2.1] at hc ⊢
      have heq := eintrittsframe_bei_start (verknuepfteFragmente plan) plan.plattform ρ.start hc
      refine ⟨?_, ?_, ?_⟩
      · rw [heq]; rfl
      · rw [heq]; rfl
      · rw [heq]; rfl
  | succ j ih =>
      intro c hc
      cases ρ.zeit.takt j with
      | wartet _ eq _ =>
          rw [eq]
          exact ih c (by simpa only [eq] using hc)
      | schritt _ step =>
          cases step with
          | kontext keinAbsturz bereit regel aus =>
              rename_i u0 plan0 spur0 c0 w0 snext
              obtain ⟨b, hi, idealStep⟩ := regel
              have hbpriv : b.Privat := hpriv b (kopf_mem hi)
              have idealPrivat : b.ideal c0 (ρ.zeit.zustand j) w0 [plan0] u0 := by
                simpa only [system, Schrittform.regel, Schrittform.mitStapelgrenze, Befehl.ideal,
                  Fragment.einheit, Beobachtung.Schrankendaten.leer] using idealStep
              obtain ⟨_, hu⟩ := (b.ideal_privat hbpriv c0 (ρ.zeit.zustand j) w0 [plan0] u0).1 idealPrivat
              obtain ⟨_, hslokal, hsstatus, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
                b.vollzug_genau_privat hbpriv
                  ((b.impl_privat hbpriv c0 (ρ.zeit.zustand j) w0 [plan0] u0).2 ⟨(by
                    obtain ⟨hpl, _⟩ := (b.ideal_privat hbpriv c0 (ρ.zeit.zustand j) w0 [plan0] u0).1 idealPrivat
                    exact hpl), hu⟩) aus
              have hsstatus' : (ρ.zeit.zustand (j + 1)).status = (ρ.zeit.zustand j).status := by
                rw [hsstatus, hu]
                rfl
              have hs : (ρ.zeit.zustand j).status c = .ruht := by
                rw [← hsstatus']
                exact hc
              by_cases hcc : c = c0
              · subst c
                obtain ⟨_kern, _offer, _dispatch, laeuft⟩ := bereit
                rw [laeuft] at hs
                cases hs
              · have hlokal : (ρ.zeit.zustand (j + 1)).lokal c = (ρ.zeit.zustand j).lokal c := by
                  rw [hslokal, hu]
                  exact b.nach_lokal_anderer hcc (ρ.zeit.zustand j)
                rw [hlokal]
                exact ih c hs
          | antwort _ astep =>
              obtain ⟨_, _, _, hnext⟩ := astep
              rw [hnext] at hc
              change (ρ.zeit.zustand j).status c = .ruht at hc
              have hres := ih c hc
              rw [hnext]
              simpa only [Zustand.antwort] using hres
          | interrupt _ istep =>
              obtain ⟨kk, irq, cc, nmi, _, _, _, _, _, _, hnext⟩ := istep
              by_cases hcw : c = cc
              · subst c
                rw [hnext] at hc
                change Function.update (ρ.zeit.zustand j).status cc .laeuft cc = .ruht at hc
                rw [Function.update_self] at hc
                cases hc
              · rw [hnext] at hc
                change Function.update (ρ.zeit.zustand j).status cc .laeuft c = .ruht at hc
                rw [Function.update_of_ne hcw] at hc
                have hlokal : (ρ.zeit.zustand (j + 1)).lokal c = (ρ.zeit.zustand j).lokal c := by
                  rw [hnext]
                  rfl
                rw [hlokal]
                exact ih c hc
          | iommu dma =>
              rw [IommuSchritt.frame dma] at hc ⊢
              exact ih c hc
          | absturz crash =>
              have hspur := crash.genau.1
              rw [hspur] at crash
              exact eintrittsdaten_nach_absturz (verknuepfteFragmente plan) plan.plattform ρ j
                (ρ.zeit.zustand (j + 1)) crash hc

end Gabbro.Core.Linken
