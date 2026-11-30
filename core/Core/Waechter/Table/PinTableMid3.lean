module
public meta import Lean

open Lean

namespace Gabbro.Core.Waechter

/-- The second middle block of measured pin hashes; `pinTable` appends the newest block. -/
public meta def pinTableMid3 : Array (Name × UInt64) :=
#[
  (`Gabbro.Core.Ast.LowLevel.InterruptsOffAussage, 10827073287286159681),
  (`Gabbro.Core.Ast.LowLevel.PriorityAtLeastAussage, 12417749029131534230),
  (`Gabbro.Core.Ast.LowLevel.SendInterruptAussage, 6357768540822180743),
  (`Gabbro.Core.Ast.LowLevel.RouteLineAussage, 2607665390531070280),
  (`Gabbro.Core.Ast.LowLevel.TimerSetAussage, 13559207940147770258),
  (`Gabbro.Core.Ast.LowLevel.WatchAussage, 16662451864265524861),
  (`Gabbro.Core.Ast.LowLevel.DebugEntryAussage, 14804689638947162663),
  (`Gabbro.Core.Ast.LowLevel.StepAussage, 13170562402780191874)
]

end Gabbro.Core.Waechter
