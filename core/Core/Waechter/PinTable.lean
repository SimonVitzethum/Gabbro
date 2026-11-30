module
public meta import Lean
public meta import Core.Waechter.Table.PinTableAlt
public meta import Core.Waechter.Table.PinTableMid
public meta import Core.Waechter.Table.PinTableMid2

open Lean

namespace Gabbro.Core.Waechter

/-- The measured hash of every pinned definition, checked by `#check_core`. -/
public meta def pinTable : Array (Name × UInt64) := pinTableAlt ++ pinTableMid ++ pinTableMid2 ++
#[
  (`Gabbro.Core.Katalog.Rows.RiscV.Lowering.LowerRiscVMixErfuellbarAussage, 16824506951751062431),
  (`Gabbro.Core.Ast.LowLevel.InterruptsOffAussage, 15708713020831429530),
  (`Gabbro.Core.Ast.LowLevel.PriorityAtLeastAussage, 3088859174717944157),
  (`Gabbro.Core.Ast.LowLevel.SendInterruptAussage, 7784228654412727580),
  (`Gabbro.Core.Ast.LowLevel.RouteLineAussage, 11913401746047436915),
  (`Gabbro.Core.Ast.LowLevel.TimerSetAussage, 11518230061439935529),
  (`Gabbro.Core.Ast.LowLevel.WatchAussage, 14932943691372802150),
  (`Gabbro.Core.Ast.LowLevel.DebugEntryAussage, 8640928096434583868),
  (`Gabbro.Core.Ast.LowLevel.StepAussage, 10638142617764228409),
  (`Gabbro.Core.Ast.LowLevel.CounterStartAussage, 7069332364335232656),
  (`Gabbro.Core.Ast.LowLevel.PerfOverflowAussage, 9532026656933212557)
]

end Gabbro.Core.Waechter
