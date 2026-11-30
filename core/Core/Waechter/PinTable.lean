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
  (`Gabbro.Core.Ast.LowLevel.CounterStartAussage, 7069332364335232656),
  (`Gabbro.Core.Ast.LowLevel.PerfOverflowAussage, 9532026656933212557),
  (`Gabbro.Core.Ast.InternalState.NachfolgerPcSchnittAussage, 1637787066958081596)
]

end Gabbro.Core.Waechter
