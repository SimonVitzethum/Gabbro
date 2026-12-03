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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 4806331652290931067),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 15446360489865797056),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 8543959416522109801),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 1398406599664616729),
  (`Gabbro.Core.Ref.ni_tiniAussage, 1223311684202876376),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 17671706019707140492),
  (`Gabbro.Core.Ref.simulates_allStepsAussage, 3096575269802769794),
  (`Gabbro.Core.Ref.simulates_allStepsByAussage, 17351346181361095780),
  (`Gabbro.Core.Ref.simulates_budgetFinalAussage, 2958978633630090355),
  (`Gabbro.Core.Ref.simulates_budgetsMetAussage, 11529070648624845053),
  (`Gabbro.Core.Ref.simulates_raceFreeAussage, 14964650563060617531),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 14041340990202985502),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Ref.elapsed_prefix_leAussage, 11344366398596551849),
  (`Gabbro.Core.Ref.elapsed_step_leAussage, 1147035813235852551),
  (`Gabbro.Core.Ref.Realization.Correct, 17715540062775783254),
  (`Gabbro.Core.Goal.GabbroGoal, 6438341304861158380),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 2229676898048085503),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 1183638299703666591),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 9536553563933172753),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 15409512797284993197),
]

end Gabbro.Core.Waechter
