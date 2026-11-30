module
public meta import Lean

open Lean

namespace Gabbro.Core.Waechter

/-- The second middle block of measured pin hashes; `pinTable` appends the newest block. -/
public meta def pinTableMid3 : Array (Name × UInt64) :=
#[
  (`Gabbro.Core.Ast.LowLevel.InterruptsOffAussage, 4666967442390024450),
  (`Gabbro.Core.Ast.LowLevel.PriorityAtLeastAussage, 5146639573811487061),
  (`Gabbro.Core.Ast.LowLevel.SendInterruptAussage, 12766251640626053796),
  (`Gabbro.Core.Ast.LowLevel.RouteLineAussage, 1520586575197458443),
  (`Gabbro.Core.Ast.LowLevel.TimerSetAussage, 13357531495082522353),
  (`Gabbro.Core.Ast.LowLevel.WatchAussage, 11916821266268475006),
  (`Gabbro.Core.Ast.LowLevel.DebugEntryAussage, 13573340616899277124),
  (`Gabbro.Core.Ast.LowLevel.StepAussage, 1109437820220971457)
]

end Gabbro.Core.Waechter
