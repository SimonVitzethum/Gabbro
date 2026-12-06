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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 4688456449585431808),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 6392384931445197605),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 1491160768330808582),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 942787435924732178),
  (`Gabbro.Core.Ref.ni_tiniAussage, 1268563951641821487),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 7291251515252891906),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 17826149488064122262),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 12820736440624107719),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 227098043147758654),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 12765514274125058057),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 17039131938111714111),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 13849253615872065738),
]

end Gabbro.Core.Waechter
