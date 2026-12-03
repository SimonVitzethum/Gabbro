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
  (`Gabbro.Core.Ref.Realization.Correct, 13867407427121152790),
  (`Gabbro.Core.Goal.GabbroGoal, 4716254002651953364),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 8763512371269279612),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 16532918953061962975),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 2142932787711548881),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 9449746516011623405),
]

end Gabbro.Core.Waechter
