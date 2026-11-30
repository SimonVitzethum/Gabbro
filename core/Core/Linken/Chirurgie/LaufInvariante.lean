module

public import Core.Linken.GegenbeispielVerknuepft

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- The proposed run invariant: a running context carries no outstanding return value and no stop
    reason. This definition is stated so the model rule it needs can be refuted explicitly. -/
def LaeufendTraegtKeinenAbschluss (frag : Fragment) (platform : Plattform)
    (ρ : I.Lauf (frag.einheit platform)) : Prop :=
  ∀ j c, (ρ.zeit.zustand j).status c = .laeuft →
    ((ρ.zeit.zustand j).lokal c).rueckgabe = none ∧
      ((ρ.zeit.zustand j).lokal c).stopp = none

/-- A frame with no stored continuation answers a `rueckVoid` with a finished stop reason and no
    return value. This is the local half of the counterexample; the frame's status field is not
    touched by the evaluation, so a running context keeps its status while gaining a stop reason. -/
theorem rueckVoid_auswerten_stopp (r : Rahmen) (hstack : r.fortsetzungen = []) :
    (Befehl.auswerten .rueckVoid r).stopp = some .fertig ∧
      (Befehl.auswerten .rueckVoid r).rueckgabe = none := by
  rw [Befehl.auswerten, Rahmen.rueckkehr, hstack]
  exact ⟨rfl, rfl⟩

end Gabbro.Core.Linken
