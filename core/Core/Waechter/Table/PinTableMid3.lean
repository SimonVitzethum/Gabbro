module
public meta import Lean

open Lean

namespace Gabbro.Core.Waechter

/-- The second middle block of measured pin hashes; `pinTable` appends the newest block. -/
public meta def pinTableMid3 : Array (Name × UInt64) :=
#[
  (`Gabbro.Core.Ast.LowLevel.InterruptsOffAussage, 3872417237173128599),
  (`Gabbro.Core.Ast.LowLevel.PriorityAtLeastAussage, 172742394376013292),
  (`Gabbro.Core.Ast.LowLevel.SendInterruptAussage, 3729622024725587001),
  (`Gabbro.Core.Ast.LowLevel.RouteLineAussage, 6171158235975290466),
  (`Gabbro.Core.Ast.LowLevel.TimerSetAussage, 12099156183597610864),
  (`Gabbro.Core.Ast.LowLevel.WatchAussage, 13914074650091440827),
  (`Gabbro.Core.Ast.LowLevel.DebugEntryAussage, 5496557218011704129),
  (`Gabbro.Core.Ast.LowLevel.StepAussage, 5167573092751137216)
]

end Gabbro.Core.Waechter
