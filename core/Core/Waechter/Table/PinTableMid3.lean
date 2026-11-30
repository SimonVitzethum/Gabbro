module
public meta import Lean

open Lean

namespace Gabbro.Core.Waechter

/-- The second middle block of measured pin hashes; `pinTable` appends the newest block. -/
public meta def pinTableMid3 : Array (Name × UInt64) :=
#[
  (`Gabbro.Core.Ast.LowLevel.InterruptsOffAussage, 15708713020831429530),
  (`Gabbro.Core.Ast.LowLevel.PriorityAtLeastAussage, 3088859174717944157),
  (`Gabbro.Core.Ast.LowLevel.SendInterruptAussage, 7784228654412727580),
  (`Gabbro.Core.Ast.LowLevel.RouteLineAussage, 11913401746047436915),
  (`Gabbro.Core.Ast.LowLevel.TimerSetAussage, 11518230061439935529),
  (`Gabbro.Core.Ast.LowLevel.WatchAussage, 14932943691372802150),
  (`Gabbro.Core.Ast.LowLevel.DebugEntryAussage, 8640928096434583868),
  (`Gabbro.Core.Ast.LowLevel.StepAussage, 10638142617764228409)
]

end Gabbro.Core.Waechter
