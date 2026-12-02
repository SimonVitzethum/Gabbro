module
public meta import Lean

open Lean

namespace Gabbro.Core.Waechter

/-- The middle block of measured pin hashes; `pinTable` appends the newest block. -/
public meta def pinTableMid : Array (Name × UInt64) :=
#[
  (`Gabbro.Core.Annahme.DomaenenKohaerenzUnentscheidbarAussage, 3338868224119802886),
]

end Gabbro.Core.Waechter
