module

public import Core.Ast.Semantik.Runtime.Regeln
public import Core.Ast.Semantik.Runtime.Frame
public import Core.Ast.Semantik.Runtime.Klasse.Klasse
public import Core.Ast.Semantik.Elaborierung
public import Core.Beobachtung.Schranken
public import Core.Annahme.Klausel.Wirkung.Aufruf
public import Core.Annahme.Klausel.Wirkung.Formen
public import Core.Annahme.Klausel.Wirkung.Geradlinig

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Wirkung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

def rufStellenAux : List Befehl → Nat → List (Nat × Identifier)
  | [], _k => []
  | b :: rest, k =>
      match rufName b with
      | some name => (k, name) :: rufStellenAux rest (k + 1)
      | none => rufStellenAux rest (k + 1)

/-- Call sites of a body slice with their offsets, in order. -/

def rufStellen (body : List Befehl) : List (Nat × Identifier) :=
  rufStellenAux body 0

def restKosten (code : List Befehl) (f : Identifier) (k : Nat) : Nat :=
  let body := koerperVon code f
  let nach := (rufStellen body).filter fun s => decide (k ≤ s.1)
  (body.length - k) + ((nach.map fun s => (koerperVon code s.2).length).sum)

/-- Every non-entry body is call-free: only the entry function may call.
    Together with the next condition this leaves exactly one call level. -/

def blaetterRein (code : List Befehl) (haupt : Identifier) : Bool :=
  match parseStruktur code 0 (code.length + 1) with
  | none => false
  | some tab =>
      tab.all fun e =>
        decide (e.1.val = haupt.val) || (rufStellen (koerperVon code e.1)).isEmpty

/-- The entry function never calls itself. -/

def hauptNichtSelbst (code : List Befehl) (haupt : Identifier) : Bool :=
  decide (haupt.val ∉ ((rufStellen (koerperVon code haupt)).map fun s => s.2.val))

def endetMitRueckkehr (code : List Befehl) : Bool :=
  match parseStruktur code 0 (code.length + 1) with
  | none => false
  | some tab =>
      tab.all fun e =>
      match (koerperVon code e.1).reverse with
      | [] => false
      | last :: _rest => istRueckkehr last

/-- Defined names are unique, so a definition executes only at its static
    position and registers its static address. -/

def kostenEinfach (code : List Befehl) (haupt : Identifier) : Nat :=
  restKosten code haupt 0

/-- The entry target named by the first `starte` instruction, if any. -/

end Gabbro.Core.Annahme.Klausel.Wirkung
