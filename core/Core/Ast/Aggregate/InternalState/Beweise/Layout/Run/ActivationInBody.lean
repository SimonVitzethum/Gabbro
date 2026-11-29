/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Run/ActivationInBody.lean
  Subject:   Frame-level body invariant: an active or saved function name owns a
             still-installed function whose header precedes the corresponding
             instruction pointer and whose jump target follows it. The header
             consequence is proved; the generic body-internal step transport is
             left open.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.FunctionBody
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.FunktionenHerkunft

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

/-- A named instruction pointer lies in the body of a named installed function:
    a definition header with that name precedes it, and the header's jump target
    follows it. -/
def ImRumpfVon (u : Ast.Unit) (fs : List Funktion) (name : Identifier) (pc : Nat) : Prop :=
  ∃ f ∈ fs, f.name = name ∧
    ∃ d skip ps res g m calls eff,
      (programm u).code[d]? =
        some (Befehl.definiere name ps res g skip m calls eff) ∧
      f.adresse = d + 1 ∧ d < pc ∧ pc < d + skip

/-- Every active function and every saved continuation names a still-installed
    function whose body contains the corresponding instruction pointer. -/
def ActivationInBody (u : Ast.Unit) (r : Rahmen) : Prop :=
  (∀ name, r.funktion = some name → ImRumpfVon u r.funktionen name r.pc) ∧
  (∀ k ∈ r.fortsetzungen, ∀ name, k.funktion = some name →
    ImRumpfVon u r.funktionen name k.pc)

/-- An activated frame cannot stand at a definition header: the active function's
    header precedes the pointer, and its body contains no definition header. -/
theorem ActivationInBody_beiDefiniere (u : Ast.Unit) {r : Rahmen}
    (ok : ActivationInBody u r) {b : Befehl}
    (head : (programm u).code[r.pc]? = some b)
    {name : Identifier} {ps : List (Ty .value)} {res : Option (Ty .value)}
    {g skip : Nat} {m : Bool} {calls : List Rufstelle} {eff : Option (List CarrierEffect)}
    (bEq : b = Befehl.definiere name ps res g skip m calls eff) :
    r.funktion = none := by
  cases hfun : r.funktion with
  | none => rfl
  | some fname =>
      obtain ⟨f, fmem, fnameEq, d, skip', ps', res', g', m', calls', eff',
        header, adr, dlt, plt⟩ := ok.1 fname hfun
      have header' : (programm u).code[d]? =
          some (Befehl.definiere fname ps' res' g' skip' m' calls' eff') := by
        simpa only [fnameEq] using header
      have atHead : (programm u).code[r.pc]? =
          some (Befehl.definiere name ps res g skip m calls eff) := by
        simpa only [bEq] using head
      exact (functionBody_noDefine_punkt u header' r.pc (by omega) plt
        name ps res g skip m calls eff atHead).elim

/-- Entering an installed function places the new pointer strictly inside that
    function's body. -/
theorem ImRumpfVon_eintritt (u : Ast.Unit) {r : Rahmen} {name : Identifier} {f : Funktion}
    (herkunft : FunktionenHerkunft u r) (fmem : f ∈ r.funktionen) (fname : f.name = name) :
    ImRumpfVon u r.funktionen name f.adresse := by
  obtain ⟨d, skip, header, adr⟩ := herkunft f fmem
  have header' : (programm u).code[d]? =
      some (Befehl.definiere name f.parameter f.result f.konstanten skip
        f.misstAbstieg f.ruft f.effects) := by
    simpa only [fname] using header
  refine ⟨f, fmem, fname, d, skip, f.parameter, f.result, f.konstanten,
    f.misstAbstieg, f.ruft, f.effects, header', adr, ?_, ?_⟩
  · rw [adr]
    omega
  · rw [adr]
    have hs := definiere_skip_gt_eins u header'
    omega

/-- The body invariant holds at a freshly started frame. -/
theorem ActivationInBody.start (u : Ast.Unit) (scope : Scope) (pc : Nat)
    (platform : Plattform) (regions : List Strecke)
    (kanaele : Endpunkt → Nat → Option Handle) :
    ActivationInBody u
      ({ Rahmen.start scope with pc := pc, platform := platform,
          arrivalRegions := regions, kanaele := kanaele } : Rahmen) := by
  constructor
  · intro name h
    simp only [Rahmen.start] at h
    cases h
  · intro k mem
    simp only [Rahmen.start] at mem
    cases mem

/-- Halting keeps the body invariant. -/
theorem ActivationInBody.halt (u : Ast.Unit) {r : Rahmen}
    (ok : ActivationInBody u r) (reason : Abschluss) :
    ActivationInBody u (r.halt reason) := by
  constructor
  · intro name h
    simpa only [Rahmen.halt] using ok.1 name h
  · intro k mem name h
    simpa only [Rahmen.halt] using ok.2 k mem name h

/-- Kindling a fresh frame clears the body invariant's premise. -/
theorem ActivationInBody.kind (u : Ast.Unit) {r : Rahmen}
    (ok : ActivationInBody u r) (pc : Nat) :
    ActivationInBody u (r.kindRahmen pc) := by
  constructor
  · intro name h
    simp only [Rahmen.kindRahmen] at h
    cases h
  · intro k mem
    simp only [Rahmen.kindRahmen] at mem
    cases mem

end Gabbro.Core.Ast.InternalState
