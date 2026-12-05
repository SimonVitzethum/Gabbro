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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 1898761423256951448),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 5343189992181095153),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 1025401260062867090),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 1676666329212566709),
  (`Gabbro.Core.Ref.ni_tiniAussage, 14747488663201888012),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 7748695193263701363),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 10775822813968994876),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 4912442779957073200),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 1235688759948465374),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 14949298712874624401),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 17688969360429627920),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 17396754736517210385),
]

end Gabbro.Core.Waechter
