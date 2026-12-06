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
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 2623581136577434709),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 2369265716393277836),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 12980262174771443377),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 1956606795689288304),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 6577520592337443814),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 9311440836190279564),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 8561964005235890178),
]

end Gabbro.Core.Waechter
