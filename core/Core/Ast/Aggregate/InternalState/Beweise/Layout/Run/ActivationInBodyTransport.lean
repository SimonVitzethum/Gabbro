/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Run/ActivationInBodyTransport.lean
  Subject:   Pointer and halt helpers for step-level transport of the frame
              body invariant: a static target stays inside the body and a
              halting evaluation keeps the pointer.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.FunctionBodyZieleStrikt
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.ActivationInBody
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.FunctionHasContinuation
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.NachfolgerPcSchnitt
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.Lage.ImRumpfWeiter
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.FunktionenHerkunftLauf
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

/-- A named pointer inside a body stays inside it when the function list grows. -/
theorem ImRumpfVonMitFunktionen {u : Ast.Unit} {fs fs' : List Funktion} {name : Identifier}
    {pc : Nat} (ok : ImRumpfVon u fs name pc)
    (sub : ∀ f ∈ fs, f ∈ fs') : ImRumpfVon u fs' name pc := by
  rcases ok with ⟨f, fmem, fname, d, skip, ps, res, g, m, calls, eff,
    header, adr, dlt, plt⟩
  exact ⟨f, sub f fmem, fname, d, skip, ps, res, g, m, calls, eff,
    header, adr, dlt, plt⟩

/-- A static jump target of a command in a body lies strictly inside that body. -/
theorem ImRumpfVonSprung (u : Ast.Unit) {fs : List Funktion} {name : Identifier}
    {pc : Nat} (ok : ImRumpfVon u fs name pc) {b : Befehl}
    (head : (programm u).code[pc]? = some b) {t : Nat}
    (ht : t ∈ schnittSprungZiele b pc) : ImRumpfVon u fs name t := by
  rcases ok with ⟨f, fmem, fname, d, skip, ps, res, g, m, calls, eff,
    header, adr, dlt, plt⟩
  have ziele := functionBody_ZieleImRumpfStrikt u (pc := d) header pc b dlt plt head
  have tb := ziele.1 t ht
  refine ⟨f, fmem, fname, d, skip, ps, res, g, m, calls, eff,
    header, adr, ?_, ?_⟩ <;> omega

/-- A halting evaluation keeps the program counter at the current instruction. -/
theorem auswerten_stopp_pc (b : Befehl) (r : Rahmen) (live : Nat → Bool)
    (hcall : IstRufOderRueckkehr b = false) (rStopp : r.stopp = none)
    (hstop : (b.auswerten r live).stopp ≠ none) :
    (b.auswerten r live).pc = r.pc := by
  have hpure (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
  simp only [IstRufOderRueckkehr, Bool.false_eq_true] at hcall
  cases b <;> try cases hcall
  all_goals
    simp only [Befehl.auswerten, Zugriffsform.uebertrag, Fadenform.uebertrag,
      Rahmen.schreibe, Rahmen.weiter, Rahmen.halt, Rahmen.bindeGelesen,
      Rahmen.installSchema, Rahmen.bindeRegion, Rahmen.ruf, Rahmen.setzeMass,
      Rahmen.pass, Id.run, hpure, rStopp] at hstop ⊢
    repeat' split at *
    all_goals
      first
      | rfl
      | exact (hstop rfl).elim
      | exact (hstop rStopp).elim
      | contradiction
      | omega
      | aesop

end Gabbro.Core.Ast.InternalState
