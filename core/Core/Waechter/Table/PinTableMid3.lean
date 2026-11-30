module
public meta import Lean

open Lean

namespace Gabbro.Core.Waechter

/-- The second middle block of measured pin hashes; `pinTable` appends the newest block. -/
public meta def pinTableMid3 : Array (Name × UInt64) :=
#[
  (`Gabbro.Core.Ast.LowLevel.InterruptsOffAussage, 2624810172138009140),
  (`Gabbro.Core.Ast.LowLevel.PriorityAtLeastAussage, 16819515711377646447),
  (`Gabbro.Core.Ast.LowLevel.SendInterruptAussage, 6125671381468920922),
  (`Gabbro.Core.Ast.LowLevel.RouteLineAussage, 3247063142374267297),
  (`Gabbro.Core.Ast.LowLevel.TimerSetAussage, 14306021402466112187),
  (`Gabbro.Core.Ast.LowLevel.WatchAussage, 10652017743231773600),
  (`Gabbro.Core.Ast.LowLevel.DebugEntryAussage, 13615134139006556770),
  (`Gabbro.Core.Ast.LowLevel.StepAussage, 4508720440556169387)
]

end Gabbro.Core.Waechter
