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
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 3428830835715900096),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 5509927075351338823),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 7722833947721712832),
  (`Gabbro.Core.Ref.ni_tiniAussage, 12355937099066802161),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 1927952040588110273),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 17957148901336652702),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 14425337328347122523),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 18344097190962213496),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 16719504395798512006),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 11980694448111773397),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 11239919574992170381),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 15486141003610686584),
]

end Gabbro.Core.Waechter
