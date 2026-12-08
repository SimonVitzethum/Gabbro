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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 9576563684329264625),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 11672627490582674140),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 16132042654035359983),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 4654142695291812095),
  (`Gabbro.Core.Ref.ni_tiniAussage, 5215013420616460486),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 967244179091890214),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 13879290409806369645),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 17403540869941667983),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 18344097190962213496),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 6473545971705817157),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 5071645982552638525),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 18053689744194275429),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 18264643853728555672),
]

end Gabbro.Core.Waechter
