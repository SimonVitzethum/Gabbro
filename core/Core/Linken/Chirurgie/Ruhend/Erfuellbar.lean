module

public import Core.Linken.Chirurgie.Ruhend.Aufwecken

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- A fragment whose handler context enters at position three. -/
def inhaltsloserEintritt : Fragment :=
  { code := [], klauseln := .leer, eingang := [],
    eintritte := fun c => if c = .handler 0 0 0 then some 3 else none,
    speicher := .leer }

/-- The resting invariant is not vacuous: a handler rests at boot with its declared entry frame,
    and a delivery raises it to running without touching that frame. -/
theorem ruhendTraegtEintritt_erfuellbar :
    ∃ (frag : Fragment) (platform : Plattform) (a : AussenStart) (c : Kontext),
      let s := (I.startzustand (frag.einheit platform) a).2
      s.status c = .ruht ∧
      s.lokal c = Eintrittsframe frag platform c ∧
      (frag.eintritte c).getD 0 = 3 ∧
      (Zustandseintritt s 0 (0, 0) c false).status c = .laeuft ∧
      (Zustandseintritt s 0 (0, 0) c false).lokal c = s.lokal c := by
  let c : Kontext := .handler 0 0 0
  let a : AussenStart := ⟨0, fun _ => none, [], fun _ => none, AussenSicht.leer⟩
  refine ⟨inhaltsloserEintritt, .x86_64, a, c, ?_, ?_, ?_, ?_, ?_⟩
  · have hne : ¬(c = eintritt) := by unfold c; intro h; cases h
    simp only [I.startzustand, Zustand.start, Fragment.einheit, startdaten, hne, if_false]
  · simp only [I.startzustand, Zustand.start, Fragment.einheit, startdaten, Eintrittsframe,
      Rahmen.start, c, if_neg (by decide : ¬(.handler 0 0 0 : Kontext) = eintritt)]
  · simp only [inhaltsloserEintritt, c, if_true, Option.getD_some]
  · simp only [Zustandseintritt, Function.update_self]
  · rfl

end Gabbro.Core.Linken
