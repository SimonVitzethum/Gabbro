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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 14318283282992542678),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 6045070593323303214),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 7857581132131212142),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 7561204380706630592),
  (`Gabbro.Core.Ref.ni_tiniAussage, 12798458105941204617),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 16365302807322504488),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 14750483825200356810),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 5795989346206267306),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 3537679169775311979),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 13196627636198839212),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 9776024105376251217),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 16453880574035809178),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 2568639139343543062),
]

end Gabbro.Core.Waechter
