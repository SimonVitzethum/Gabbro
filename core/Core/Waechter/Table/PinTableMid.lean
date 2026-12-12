module
public meta import Lean

open Lean

namespace Gabbro.Core.Waechter

/-- The middle block of measured pin hashes; `pinTable` appends the newest block. -/
public meta def pinTableMid : Array (Name × UInt64) :=
#[
  (`Gabbro.Core.Assumption.DomainCoherenceUndecidableStatement, 16186600599089060185),
]

end Gabbro.Core.Waechter
