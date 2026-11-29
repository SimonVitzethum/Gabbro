module

public import Core.Linken.Chirurgie.RegionInvarianz
public import Core.Linken.Chirurgie.Takt
public import Core.Linken.Chirurgie.SegmentEintritt

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- The liveness map is unchanged on a tick of the linked whole that offers no crash. Answer,
    interrupt, IOMMU and private context steps preserve the map; a crash is excluded by its offer. -/
theorem regionLive_ohne_absturz (plan : Bauplan)
    (hpriv : ∀ b ∈ (verknuepfteFragmente plan).code, b.Privat)
    (ρ : I.Lauf ((verknuepfteFragmente plan).einheit plan.plattform)) (j : Nat)
    (hcrash : ¬ AbsturzAngeboten ((verknuepfteFragmente plan).einheit plan.plattform).katalog
      ρ.hw j) :
    Gabbro.Core.Ast.Semantik.Zustand.regionLive (ρ.zeit.zustand (j + 1)) =
      Gabbro.Core.Ast.Semantik.Zustand.regionLive (ρ.zeit.zustand j) := by
  cases ρ.zeit.takt j with
  | wartet _ eq _ => rw [eq]
  | schritt _ step =>
    cases step with
    | kontext _ _ regel aus => exact kontext_regionLive_regel plan hpriv regel aus
    | antwort _ antwort => exact antwort_regionLive antwort
    | interrupt _ interrupt => exact interrupt_regionLive interrupt
    | iommu dma => exact iommu_regionLive dma
    | absturz crash => exact (hcrash crash.1).elim

/-- At a non-crash tick of the linked whole, a running context is either untouched or takes a
    private frame step. The latter is supplied when the whole's head at the acting context is a
    head of the module at the relocated state; the former is carried by the invariance lemmas for
    other contexts, answers, interrupts and IOMMU steps. -/
theorem stimmtOderPrivat_ohne_absturz (plan : Bauplan)
    (hpriv : ∀ b ∈ (verknuepfteFragmente plan).code, b.Privat)
    (m : Modul) (off : Nat) (c : Kontext)
    (ρ : I.Lauf ((verknuepfteFragmente plan).einheit plan.plattform)) (j : Nat)
    (hcrash : ¬ AbsturzAngeboten ((verknuepfteFragmente plan).einheit plan.plattform).katalog
      ρ.hw j)
    (hclaeuft : (ρ.zeit.zustand j).status c = .laeuft)
    (hpc : off ≤ ((ρ.zeit.zustand j).lokal c).pc)
    (hhead : ∀ b : Befehl,
      kopf (verknuepfteFragmente plan).code (ρ.zeit.zustand j) c = some b →
      kopf m.fragment.code (zustandImModul off c (ρ.zeit.zustand j)) c = some b) :
    StimmtAmKontext c (ρ.zeit.zustand (j + 1)) (ρ.zeit.zustand j) ∨
      ∃ b : Befehl, b.Privat ∧
        kopf m.fragment.code (zustandImModul off c (ρ.zeit.zustand j)) c = some b ∧
        StimmtAmKontext c (zustandImModul off c (ρ.zeit.zustand (j + 1)))
          (b.nach c (zustandImModul off c (ρ.zeit.zustand j))) := by
  cases ρ.zeit.takt j with
  | wartet _ eq _ =>
    left
    rw [eq]
    exact ⟨rfl, rfl⟩
  | schritt _ step =>
    cases step with
    | kontext keinAbsturz bereit regel aus =>
      rename_i u0 plan0 spur0 c0 w0 snext
      obtain ⟨i, hi, idealStep⟩ := regel
      have hbmem : i ∈ (verknuepfteFragmente plan).code := kopf_mem hi
      have hbpriv : i.Privat := hpriv i hbmem
      by_cases hci : c0 = c
      · subst c0
        right
        refine ⟨i, hbpriv, hhead i hi, ?_⟩
        have idealPrivat : i.ideal c (ρ.zeit.zustand j) w0 [plan0] u0 := by
          simpa only [system, Schrittform.regel, Schrittform.mitStapelgrenze, Befehl.ideal,
            Fragment.einheit, Beobachtung.Schrankendaten.leer] using idealStep
        obtain ⟨hpl, hu⟩ := (i.ideal_privat hbpriv c (ρ.zeit.zustand j) w0 [plan0] u0).1 idealPrivat
        have himpl : i.impl c (ρ.zeit.zustand j) w0 [plan0] u0 :=
          (i.impl_privat hbpriv c (ρ.zeit.zustand j) w0 [plan0] u0).2 ⟨hpl, hu⟩
        obtain ⟨_, hlokal, hstatus, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
          i.vollzug_genau_privat hbpriv (w := w0) himpl aus
        have hZU : StimmtAmKontext c (zustandImModul off c (ρ.zeit.zustand (j + 1)))
            (zustandImModul off c u0) := by
          unfold StimmtAmKontext
          constructor
          · change (ρ.zeit.zustand (j + 1)).status c = u0.status c
            rw [hstatus]
          · rw [zustandImModul_frame, zustandImModul_frame, hlokal]
        rw [← zustandImModul_nach_privat off c i hbpriv (ρ.zeit.zustand j) hpc, ← hu]
        exact hZU
      · left
        exact StimmtAmKontext_nach_kontext_anderer (verknuepfteFragmente plan) plan.plattform
          ρ.hw j c0 c (ρ.zeit.zustand j) (ρ.zeit.zustand (j + 1)) w0 spur0 i plan0 hbpriv hclaeuft
          (fun h => hci h) hi u0 ⟨i, hi, idealStep⟩ aus
    | antwort _ antwort =>
      left
      obtain ⟨_, _, _, hnext⟩ := antwort
      have hmem := stimmtAmKontext_nach_antwort c (ρ.zeit.zustand j) _
      unfold StimmtAmKontext at hmem ⊢
      constructor
      · change (ρ.zeit.zustand (j + 1)).status c = (ρ.zeit.zustand j).status c
        rw [hnext]
        exact hmem.1
      · change (ρ.zeit.zustand (j + 1)).lokal c = (ρ.zeit.zustand j).lokal c
        rw [hnext]
        exact hmem.2
    | interrupt _ interrupt =>
      left
      exact StimmtAmKontext_nach_interrupt c interrupt hclaeuft
    | iommu dma =>
      left
      exact StimmtAmKontext_nach_iommu c dma
    | absturz crash =>
      exact (hcrash crash.1).elim

end Gabbro.Core.Linken
