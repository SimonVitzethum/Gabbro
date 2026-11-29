module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderLauf

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Expression code never installs a definition header. -/
theorem Ausdruckscode.keinDefiniere {code : List Befehl} (h : Ausdruckscode code) :
    ∀ (i : Nat) (b : Befehl), code[i]? = some b →
      ∀ name ps res g skip m calls eff, b ≠ Befehl.definiere name ps res g skip m calls eff := by
  intro i b lookup name ps res g skip m calls eff hb
  have step := h i b lookup
  rcases step.2 (Rahmen.start []) with advances | stopped
  · have funEq := congrArg Rahmen.funktionen advances.2.2
    rw [hb] at funEq
    simp only [Befehl.auswerten, Rahmen.start] at funEq
    cases funEq
  · have stopEq := congrArg Rahmen.stopp stopped
    rw [hb] at stopEq
    simp only [Befehl.auswerten, Rahmen.start, Rahmen.halt, Option.some.injEq,
      reduceCtorEq, false_and] at stopEq


end Gabbro.Core.Beobachtung
