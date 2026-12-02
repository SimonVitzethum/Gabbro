module
public meta import Lean

open Lean

namespace Gabbro.Core.Waechter

/-- The first block of measured pin hashes; `pinTable` appends the newer block. -/
public meta def pinTableAlt : Array (Name × UInt64) :=
#[
  (`Gabbro.Core.Ast.FutureOwnership.FutureOwnershipCompletenessAussage, 10130963525936084950),
  (`Gabbro.Core.Ast.FutureOwnership.FutureOwnershipSoundnessAussage, 6392099778680415608),
  (`Gabbro.Core.Ast.FutureOwnership.FutureOwnershipErfuellbarAussage, 10616707823723429587),
]

end Gabbro.Core.Waechter
