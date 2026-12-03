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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 17154022918577731084),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 10279349933919475613),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 3750187511853703877),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 17302437221845787393),
  (`Gabbro.Core.Ref.ni_tiniAussage, 6621003243334473116),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 151218436296016434),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 8133302459944333374),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 14699208068900993463),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 9811791372088783161),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 5061056860863352448),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 11361842090967235877),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 17354811986785072203),
]

end Gabbro.Core.Waechter
