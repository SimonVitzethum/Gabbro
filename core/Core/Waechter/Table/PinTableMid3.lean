module
public meta import Lean

open Lean

namespace Gabbro.Core.Waechter

/-- The second middle block of measured pin hashes; `pinTable` appends the newest block. -/
public meta def pinTableMid3 : Array (Name × UInt64) :=
#[
  (`Gabbro.Core.Ast.LowLevel.InterruptsOffAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.PriorityAtLeastAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.SendInterruptAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.RouteLineAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.TimerSetAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.WatchAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.DebugEntryAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.StepAussage, 0)
]

end Gabbro.Core.Waechter
