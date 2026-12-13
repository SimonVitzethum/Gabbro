module
public meta import Lean
public meta import Core.Waechter.Table.PinTableAlt
public meta import Core.Waechter.Table.PinTableMid
public meta import Core.Waechter.Table.PinTableMid2
public meta import Core.Waechter.Table.PinTableMid3
public meta import Core.Waechter.Table.RegistryPinRoot

open Lean

namespace Gabbro.Core.Waechter

/-- The measured hash of every pinned definition, checked by `#check_core`. -/
public meta def pinTable : Array (Name × UInt64) := pinTableAlt ++ pinTableMid ++ pinTableMid2 ++ pinTableMid3 ++ 
#[
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 7784074941763321676),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 6271717628915499079),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 16756011413007861832),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 1559052442280602829),
  (`Gabbro.Core.Ref.ni_tiniAussage, 1141093045638392724),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 10029636673210011137),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 5806705562751264871),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 11098831303279595020),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 13783358181992562017),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 15312383807626998554),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 7379146476807805338),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 2237587030819103600),
  (`Gabbro.Core.Ref.stmtSchema, 0),
  (`Gabbro.Core.Waechter.registryPinRoot, 0),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 0),
]

end Gabbro.Core.Waechter
