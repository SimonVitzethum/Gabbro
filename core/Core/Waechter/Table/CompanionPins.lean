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
  (`Gabbro.Core.Katalog.Rows.FaultScheduleWithinEnvelopeAussage.erfuellbar, 6850549934794380507),
  (`Gabbro.Core.Katalog.Rows.FaultScheduleWithinEnvelopeAussage.nichtTrivial, 9760094932543522482),
  (`Gabbro.Core.Katalog.Rows.HammerReachAussage.erfuellbar, 6782286946374145763),
  (`Gabbro.Core.Katalog.Rows.HammerReachAussage.nichtTrivial, 2317794244230503094)]

end Gabbro.Core.Waechter
