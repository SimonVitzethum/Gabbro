module
public meta import Lean
public meta import Core.Waechter.Table.PinTableAlt
public meta import Core.Waechter.Table.PinTableMid
public meta import Core.Waechter.Table.PinTableMid2
public meta import Core.Waechter.Table.PinTableMid3

open Lean

namespace Gabbro.Core.Waechter

/-- The measured hash of every pinned definition, checked by `#check_core`. -/
public meta def pinTable : Array (Name × UInt64) := pinTableAlt ++ pinTableMid ++ pinTableMid2 ++ pinTableMid3 ++ 
#[
  (`Gabbro.Core.Ast.LowLevel.CounterStartAussage, 7993106187567346571),
  (`Gabbro.Core.Ast.LowLevel.PerfOverflowAussage, 5012685373616381478),
  (`Gabbro.Core.Ast.InternalState.NachfolgerPcSchnittAussage, 1637787066958081596),
  (`Gabbro.Core.Ast.LowLevel.Device.EnableDmaAussage, 11336060657494253820)
]

end Gabbro.Core.Waechter
