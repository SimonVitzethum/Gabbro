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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 2649800874869542927),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 16607000743047130112),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 4032721725593609729),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 1398406599664616729),
  (`Gabbro.Core.Ref.ni_tiniAussage, 1223311684202876376),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 4614795878204954252),
  (`Gabbro.Core.Ref.simulates_allStepsAussage, 13607089953517948722),
  (`Gabbro.Core.Ref.simulates_allStepsByAussage, 16626895098562253220),
  (`Gabbro.Core.Ref.simulates_budgetFinalAussage, 7143908093524081719),
  (`Gabbro.Core.Ref.simulates_budgetsMetAussage, 1350104730476346577),
  (`Gabbro.Core.Ref.simulates_raceFreeAussage, 17531805540100877263),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 9399270706307984462),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Ref.elapsed_prefix_leAussage, 9764756299712101125),
  (`Gabbro.Core.Ref.elapsed_step_leAussage, 14763308170417614019),
  (`Gabbro.Core.Ref.Realization.Correct, 1876578984361733792),
  (`Gabbro.Core.Goal.GabbroGoal, 12530933372275681869),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 2717264766982956035),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 18112546017527724527),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 7080192764854072373),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 17760720310111646502),
]

end Gabbro.Core.Waechter
