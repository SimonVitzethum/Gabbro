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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 4310057617994878111),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 3956156646292238922),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 9962353931172903570),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 17302437221845787393),
  (`Gabbro.Core.Ref.ni_tiniAussage, 6621003243334473116),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 15420355760149281223),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 10527406306774586993),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 9558219567559388622),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 6196240339894765427),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 14545211612829170211),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 5258367443593069253),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 17235965386287337790),
]

end Gabbro.Core.Waechter
