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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 3040866783069323525),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 4330818617997413817),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 15584002848865213537),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 7561204380706630592),
  (`Gabbro.Core.Ref.ni_tiniAussage, 12798458105941204617),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 6048253778100778563),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 6119448038542354357),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 12865735313803414159),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 18344097190962213496),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 13196627636198839212),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 9121826515499662442),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 7397282325357326337),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 17857910362714075890),
]

end Gabbro.Core.Waechter
