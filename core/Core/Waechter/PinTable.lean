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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 15615896887757307666),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 15549490725681025591),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 11847161554841819959),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 17302437221845787393),
  (`Gabbro.Core.Ref.ni_tiniAussage, 6621003243334473116),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 2692487664517006155),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 14456488113487289396),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 15677693828616596440),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 12409660109243685376),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 184901674758012417),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 17673752053264456328),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 12931573725956205065),
]

end Gabbro.Core.Waechter
