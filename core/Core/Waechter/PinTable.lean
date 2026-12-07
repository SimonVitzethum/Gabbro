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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 1353031420580004920),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 9490174152069093572),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 13521723283003263120),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 3259126151393176433),
  (`Gabbro.Core.Ref.ni_tiniAussage, 9824494726031187112),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 7611854361064034265),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 5408083689212488663),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 14255761337273761348),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 3537679169775311979),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 630491759367932692),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 2639720468100230631),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 6118637225224913707),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 4010532967226288550),
]

end Gabbro.Core.Waechter
