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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 12905623644849621871),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 17803106580032394110),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 7219615111822697470),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 17302437221845787393),
  (`Gabbro.Core.Ref.ni_tiniAussage, 6621003243334473116),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 5970452199408013987),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 7314602436918733013),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 712681289056533794),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 6196240339894765427),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 6630108128051554411),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 2184339066454652773),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 14917438275406331665),
]

end Gabbro.Core.Waechter
