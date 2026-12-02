module

public import Core.Annahme.Klausel.Wirkung.Pruefer
public import Core.Annahme.Klausel.Wirkung.Aufruf
public import Core.Annahme.Klausel.Wirkung.Invarianten

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Wirkung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

/-- The shared witness function: a single nullary body entered once.
    Every clause below is decided over this shape. -/
def zeugF : Identifier :=
  keywordName 'f' [] (by decide) (fun _ member => (List.not_mem_nil member).elim)

/-- The shared witness code: one definition with a returning body, entered
    once through the start instruction. -/
def zeugCode : List Befehl :=
  [.definiere zeugF [] none 0 2 false [] none, .rueckVoid, .starte zeugF, .ende]

/-- A call of `f` is entered between two states of context `c`: the frame
    carries another function before and `f` after. This is the generic call
    level every call clause is stated over; the run induction that carries
    whole calls is open work, so the counting clauses use this shape as their
    pinned reading. -/
def RufEintritt (s s' : Zustand) (c : Kontext) (f : Identifier) : Prop :=
  (s.lokal c).funktion ≠ some f ∧ (s'.lokal c).funktion = some f

/-- A call of `f` is left between two states of context `c`: the frame
    carries `f` before and either returns to another function or halts. -/
def RufAustritt (s s' : Zustand) (c : Kontext) (f : Identifier) : Prop :=
  (s.lokal c).funktion = some f ∧
    ((s'.lokal c).funktion ≠ some f ∨ (s'.lokal c).stopp.isSome = true)

/-- The memory held for a call in one state: the continuation stack with the
    regions the function arrived with. The pinned reading of the `limit`
    clause for the future `budgetsMet` leg. -/
def SpeicherMass (s : Zustand) (c : Kontext) : Nat :=
  (s.lokal c).fortsetzungen.length + (s.lokal c).arrivalRegions.length

end Gabbro.Core.Annahme.Klausel.Wirkung
