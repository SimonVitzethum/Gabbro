module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restprofil
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Seq.SeqBandNamed

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Static lifting of a braced function body to a named sequential band. This
    is the premise supplied by the statement-level lifting theorem; it is kept
    as a hypothesis here so the declaration and unit lifts stay independent of
    that proof. -/
def SeqBracedHebung : Prop :=
  ∀ {result : Option (Ty .value)} {before : Scope}
    (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
    (owner : Option Identifier) (tree : BracedBlock result before) {rows : KostenRestProfil},
    bracedRestProfil oracle pc tail tree = some rows →
      SeqBandNamed (bracedBlock tree).code (rows.map (fun row => some ⟨owner, row⟩))

end Gabbro.Core.Beobachtung
