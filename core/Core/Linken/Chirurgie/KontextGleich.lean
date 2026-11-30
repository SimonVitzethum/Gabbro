module

public import Core.Linken.Chirurgie.PrivatSchluss

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-- Two states agree at context `c`: the same status and the same frame. The head, the guard use
    and the entry condition at `c` read only these two. -/
def StimmtAmKontext (c : Kontext) (s s' : Zustand) : Prop :=
  s.status c = s'.status c ∧ s.lokal c = s'.lokal c

end Gabbro.Core.Linken
