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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 14579965439606544468),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 13521823386171484881),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 6470606540112560898),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 12061723505750176924),
  (`Gabbro.Core.Ref.ni_tiniAussage, 7135950182620889453),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 13711025996779344118),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 17137862531382065328),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 18412062425826097257),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 18344097190962213496),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 17786286278782492776),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 13918178752193806881),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 9449884107395312569),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 7230953504801010000),
]

end Gabbro.Core.Waechter
