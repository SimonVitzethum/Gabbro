module
public meta import Lean

open Lean

namespace Gabbro.Core.Waechter

/-- Measured type hashes of the satisfiability companions of pinned statements: for each name,
    a hash of the companion's name and its type only (`Pins.lean`, `companionTypeErrors`), so
    the statement's non-vacuity cannot weaken without the pin moving, while a proof change that
    keeps the type does not churn the table. Every companion of a pinned `…Statement` or
    `…Aussage` declaration must be listed here. -/
public meta def companionTypePins : Array (Name × UInt64) := #[
  (`Gabbro.Core.Katalog.Rows.FaultScheduleWithinEnvelopeAussage.erfuellbar, 0),
  (`Gabbro.Core.Katalog.Rows.FaultScheduleWithinEnvelopeAussage.nichtTrivial, 0),
  (`Gabbro.Core.Katalog.Rows.HammerReachAussage.erfuellbar, 0),
  (`Gabbro.Core.Katalog.Rows.HammerReachAussage.nichtTrivial, 0)]

end Gabbro.Core.Waechter
