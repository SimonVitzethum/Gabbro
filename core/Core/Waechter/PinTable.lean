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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 1741050804291186102),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 12512082051926332195),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 586040178946180331),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 17302437221845787393),
  (`Gabbro.Core.Ref.ni_tiniAussage, 6621003243334473116),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 4309690056399328528),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 6533811266678805008),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 13932558694496035107),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 12409660109243685376),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 2012947720580091254),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 1053349315895643551),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 9327742412757367481),
]

end Gabbro.Core.Waechter
