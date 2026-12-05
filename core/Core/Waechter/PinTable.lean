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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 11005433265857495870),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 16942442418924218798),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 5503028328557831081),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 1676666329212566709),
  (`Gabbro.Core.Ref.ni_tiniAussage, 14747488663201888012),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 18173881533131900649),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 16986098340235941378),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 14494132483713176262),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 3555388816786518235),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 2468979143622900269),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 12095250050411770936),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 15346199880443412885),
]

end Gabbro.Core.Waechter
