module

public import Core.Linken.SchrittProjektion

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- A hardware opportunity that offers nothing: no core, no interrupt, no delivery, no medium and
    no crash. At such a cut the ideal step relation admits no transition at all. -/
def ruhigeGelegenheit : Gelegenheit :=
  { core := none, interrupt := fun _ => false, interrupts := [], delivery := fun _ => false,
    medium := false, crash := false, cycles := 0 }

/-- A hardware run whose every cut is quiet. -/
def ruhigerHw : HwLauf :=
  { angebot := fun _ => ruhigeGelegenheit,
    politik := ⟨fun _ _ => AussenSicht.leer, fun _ _ _ => .warten,
      fun _ _ _ _ => none, fun _ => none⟩,
    iommuGelegenheit := fun _ => false }

/-- At a quiet cut the ideal step relation admits no transition, whatever the state. This is the
    pause licence for run surgery: every whole-run tick that is not a private step of the acting
    context becomes a pause of the projected run. -/
theorem ruhigerHw_keinSchritt
    {L Ort Wert Raum Lok Grund Bedingung Wahl ι : Type} [DecidableEq L]
    (e : Einrichtung L Ort Wert Raum Lok Grund Bedingung)
    (Sy : MaschinenSystem L Ort Wert Raum Lok Grund Bedingung Wahl ι)
    (k : Katalog.Katalog) (t : Nat) (s : Zustand L Ort Wert Raum Lok Grund) :
    KeinSchritt (I.Schritt e Sy k ruhigerHw) t s := by
  intro event next step
  cases step with
  | kontext _ bereit _ _ =>
      obtain ⟨core, geleg, _, _⟩ := bereit
      simp only [ruhigerHw, HwLauf.gelegenheit, ruhigeGelegenheit] at geleg
      cases geleg
  | antwort _ h =>
      have hdel := h.1.2.1.1
      simp only [ruhigerHw, ruhigeGelegenheit, Bool.false_eq_true] at hdel
  | interrupt _ h =>
      obtain ⟨core, irq, c, nmi, hint, _, _, _, _, _, _⟩ := h
      simp only [ruhigerHw, ruhigeGelegenheit, Bool.false_eq_true] at hint
  | absturz h =>
      have hcrash := h.1.2
      simp only [ruhigerHw, ruhigeGelegenheit, Bool.false_eq_true] at hcrash
  | iommu h =>
      have hangebot := h.1
      simp only [HwLauf.iommuAngeboten, ruhigerHw, ruhigeGelegenheit, Bool.false_eq_true,
        and_false] at hangebot

end Gabbro.Core.Linken
