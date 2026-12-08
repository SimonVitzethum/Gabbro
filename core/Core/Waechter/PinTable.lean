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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 13240443359075353582),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 16491096202088752695),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 16713810246060952136),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 7722833947721712832),
  (`Gabbro.Core.Ref.ni_tiniAussage, 12355937099066802161),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 1927952040588110273),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 17957148901336652702),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 6942847640189502720),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 18344097190962213496),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 6052559093374335275),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 4034155415964658206),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 9710309103361636574),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 14390660622678218343),
]

end Gabbro.Core.Waechter
