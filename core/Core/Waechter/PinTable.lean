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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 2778673434714149230),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 3423408196589474105),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 16588392594706396950),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 942787435924732178),
  (`Gabbro.Core.Ref.ni_tiniAussage, 1268563951641821487),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 10517923588208369111),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 2369265716393277836),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 9926860456784013966),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 13676331559234624021),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 2933616702604199156),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 16323520405764978934),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 15026172508311212699),
]

end Gabbro.Core.Waechter
