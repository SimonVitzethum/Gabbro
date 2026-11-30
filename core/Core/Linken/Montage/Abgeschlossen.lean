module

public import Core.Linken.Chirurgie.Takt
public import Core.Linken.Montage.SegmentStart

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- A frame is closed when it carries a return value or a stop reason. A closed frame has no head
    and can only be reopened by a restart; unlike the refuted running invariant, this predicate is
    stable under every non-crash step. -/
def FrameAbgeschlossen (s : Zustand) (c : Kontext) : Prop :=
  (s.lokal c).rueckgabe ≠ none ∨ (s.lokal c).stopp ≠ none

/-- The closed frame keeps its predicate when the frame at the context is unchanged. -/
theorem frameAbgeschlossen_nach_lokal (c : Kontext) {s s' : Zustand}
    (hlokal : s'.lokal c = s.lokal c) :
    FrameAbgeschlossen s c → FrameAbgeschlossen s' c := by
  intro h
  unfold FrameAbgeschlossen at h ⊢
  rw [hlokal]
  exact h

/-- A closed frame has no head: a head makes the return value and the stop reason absent. -/
theorem abgeschlossen_ohne_kopf (code : List Befehl) (s : Zustand) (c : Kontext) :
    FrameAbgeschlossen s c → kopf code s c = none := by
  intro h
  cases hk : kopf code s c with
  | none => rfl
  | some b =>
      have ha := kopf_aktiv code s c b hk
      rcases h with hr | hs
      · exact (hr ha.2.1).elim
      · exact (hs ha.2.2).elim

/-- A closed frame stays closed across one non-crash tick. A step of the acting context would need
    a head, which a closed frame does not have; every other step kind leaves the frame untouched. -/
theorem abgeschlossen_bleibt_ohne_kopf (plan : Bauplan) (frag : Fragment)
    (hlink : linke plan = some frag)
    (hpriv : ∀ b ∈ (verknuepfteFragmente plan).code, b.Privat)
    (ρ : I.Lauf (frag.einheit plan.plattform)) (hρ : I.Laeufe _ ρ)
    (c : Kontext) (j : Nat)
    (hcrash : ¬ AbsturzAngeboten (frag.einheit plan.plattform).katalog ρ.hw j)
    (hclaeuft : (ρ.zeit.zustand j).status c = .laeuft) :
    FrameAbgeschlossen (ρ.zeit.zustand j) c → FrameAbgeschlossen (ρ.zeit.zustand (j + 1)) c := by
  obtain ⟨_, hfrag⟩ := linke_eq_some hlink
  subst hfrag
  intro hab
  cases ρ.zeit.takt j with
  | wartet _ eq _ =>
      rw [eq]
      exact hab
  | schritt _ step =>
      cases step with
      | kontext keinAbsturzN bereitN regel aus =>
          rename_i u0 plan0 spur0 c0 w0 snext
          by_cases hcc : c0 = c
          · subst c0
            obtain ⟨i, hi, _⟩ := regel
            change kopf (verknuepfteFragmente plan).code (ρ.zeit.zustand j) c = some i at hi
            have hnone := abgeschlossen_ohne_kopf (verknuepfteFragmente plan).code
              (ρ.zeit.zustand j) c hab
            rw [hi] at hnone
            cases hnone
          · obtain ⟨i, hi, idealStep⟩ := regel
            change kopf (verknuepfteFragmente plan).code (ρ.zeit.zustand j) c0 = some i at hi
            have hbpriv : i.Privat := hpriv i (kopf_mem hi)
            exact frameAbgeschlossen_nach_lokal c
              ((StimmtAmKontext_nach_kontext_anderer (verknuepfteFragmente plan)
                plan.plattform ρ.hw j c0 c (ρ.zeit.zustand j) (ρ.zeit.zustand (j + 1))
                w0 spur0 i plan0 hbpriv hclaeuft (fun h => hcc h) hi u0 ⟨i, hi, idealStep⟩ aus).2)
              hab
      | antwort _ astep =>
          obtain ⟨_, _, _, hnext⟩ := astep
          exact frameAbgeschlossen_nach_lokal c (by rw [hnext]; rfl) hab
      | interrupt _ istep =>
          have hstimm := StimmtAmKontext_nach_interrupt c istep hclaeuft
          obtain ⟨kk, irq, cc, nmi, _, _, _, _, _, _, hnext⟩ := istep
          by_cases hcw : c = cc
          · exact frameAbgeschlossen_nach_lokal c (by rw [hnext]; rfl) hab
          · exact frameAbgeschlossen_nach_lokal c hstimm.2 hab
      | iommu dma =>
          exact frameAbgeschlossen_nach_lokal c ((StimmtAmKontext_nach_iommu c dma).2) hab
      | absturz crash =>
          exact (hcrash crash.1).elim

/-- A closed frame stays closed from a cut to a later cut when the context runs throughout and no
    crash is offered in between. -/
theorem abgeschlossen_vorwaerts (plan : Bauplan) (frag : Fragment)
    (hlink : linke plan = some frag)
    (hpriv : ∀ b ∈ (verknuepfteFragmente plan).code, b.Privat)
    (ρ : I.Lauf (frag.einheit plan.plattform)) (hρ : I.Laeufe _ ρ)
    (c : Kontext) (i t : Nat) (hit : i ≤ t)
    (hstatus : ∀ j, i ≤ j → j ≤ t → (ρ.zeit.zustand j).status c = .laeuft)
    (hcrash : ∀ j, i ≤ j → j < t →
      ¬ AbsturzAngeboten (frag.einheit plan.plattform).katalog ρ.hw j) :
    FrameAbgeschlossen (ρ.zeit.zustand i) c → FrameAbgeschlossen (ρ.zeit.zustand t) c := by
  obtain ⟨_, hfrag⟩ := linke_eq_some hlink
  subst hfrag
  revert i
  induction t with
  | zero =>
      intro i hit _ _ hi
      have hi0 : i = 0 := by omega
      subst i
      exact hi
  | succ t ih =>
      intro i hit hstatus hcrash hi
      by_cases hit' : i ≤ t
      · have hbi := ih i hit'
          (fun j hj hjt => hstatus j hj (by omega))
          (fun j hj hjt => hcrash j hj (by omega)) hi
        exact abgeschlossen_bleibt_ohne_kopf plan (verknuepfteFragmente plan) hlink hpriv ρ hρ c t
          (hcrash t hit' (by omega)) (hstatus t hit' (by omega)) hbi
      · have hi_eq : i = t + 1 := by omega
        subst i
        exact hi

end Gabbro.Core.Linken
