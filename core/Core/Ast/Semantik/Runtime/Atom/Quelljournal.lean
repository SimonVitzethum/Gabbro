module

public import Core.Ast.Semantik.Runtime.Atom.Pegel

@[expose] public section

namespace Gabbro.Core.Beobachtung

/-- Validate the declaration and assign its site from the position of the
    executing instruction. The position survives code concatenation. -/
def quellFreigabeDeklaration (pc : Nat) (entry : Nat × ReleaseDekl) :
    Option (Nat × ReleaseDekl) :=
  if entry.2.pruefe = true ∧ entry.2.ziel = ∅ then
    some (entry.1, { entry.2 with stelle := pc })
  else none

def quellFreigabeTabellenwert {Instruktion : Type} (lese : Instruktion → Option (Nat × ReleaseDekl))
    (code : List Instruktion) (pc : Nat) : Option (Freigabe Int) :=
  (((code[pc]?).bind lese).bind (quellFreigabeDeklaration pc)).map
    fun (kanal, r) => r.freigabe kanal

def quellFreigabeAusfuehren {Instruktion : Type} (lese : Instruktion → Option (Nat × ReleaseDekl))
    (befehl : Instruktion) (pc : Nat) (vor : List (Ausgabe Int)) (wert : Int) :
    Option (List (Ausgabe Int)) :=
  ((lese befehl).bind (quellFreigabeDeklaration pc)).bind fun (_, r) => r.anhaengen vor wert

end Gabbro.Core.Beobachtung
