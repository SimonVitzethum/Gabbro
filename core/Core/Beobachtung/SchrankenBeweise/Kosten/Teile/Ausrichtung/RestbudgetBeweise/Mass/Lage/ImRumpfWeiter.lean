/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/Lage/ImRumpfWeiter.lean
  Subject:   A sequential step that is not the function's final void return
              keeps the instruction pointer inside the active function body.
              No definition, model or pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.FunctionBodyEnd
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.ActivationInBody

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik
open Gabbro.Core.Ast.InternalState

/-- A non-return instruction inside a function body has its successor still
    inside the same body. -/
theorem ImRumpfVon.weiter {u : Ast.Unit} {fs : List Funktion} {name : Identifier}
    {pc : Nat} (ok : ImRumpfVon u fs name pc) {b : Befehl}
    (head : (programm u).code[pc]? = some b) (notReturn : b ≠ Befehl.rueckVoid) :
    ImRumpfVon u fs name (pc + 1) := by
  rcases ok with ⟨f, fmem, fname, d, skip, ps, res, g, m, calls, eff,
    header, adr, dlt, plt⟩
  refine ⟨f, fmem, fname, d, skip, ps, res, g, m, calls, eff, header, adr, ?_, ?_⟩
  · omega
  · have last := functionBody_letzte (u := u) header
    have pcNeLast : pc ≠ d + skip - 1 := by
      intro eq
      subst pc
      have bEq : b = Befehl.rueckVoid := Option.some.inj (head.symm.trans last)
      exact notReturn bEq
    have skipPos : 0 < skip := by omega
    omega

/-- The active pointer of an activated frame has a sequential successor in the
    same body whenever the executed instruction is not the void return. -/
theorem ActivationInBody.weiter {u : Ast.Unit} {r : Rahmen} {b : Befehl}
    (ok : ActivationInBody u r)
    (head : (programm u).code[r.pc]? = some b) (notReturn : b ≠ Befehl.rueckVoid)
    {name : Identifier} (named : r.funktion = some name) :
    ImRumpfVon u r.funktionen name (r.pc + 1) := by
  exact ImRumpfVon.weiter (u := u) (ok.1 name named) head notReturn

end Gabbro.Core.Beobachtung
