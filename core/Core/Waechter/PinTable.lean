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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 13203842444778567902),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 10216935445091500319),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 9263814527798771729),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 6895132409851968534),
  (`Gabbro.Core.Ref.ni_tiniAussage, 4359652165880967503),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 12067432744777208490),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 1356778580287120623),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 7706323032543301600),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 4018739364493980819),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 6215193506809697220),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 17868771675078606481),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 769254963015349148),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 11911085350357535863),
]

end Gabbro.Core.Waechter
