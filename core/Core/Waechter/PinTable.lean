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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 10073024072878377667),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 2039399599106981260),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 14980283902794555589),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 1398406599664616729),
  (`Gabbro.Core.Ref.ni_tiniAussage, 1223311684202876376),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 1425338599807262600),
  (`Gabbro.Core.Ref.simulates_allStepsAussage, 12138445281206231310),
  (`Gabbro.Core.Ref.simulates_allStepsByAussage, 12587161131710370536),
  (`Gabbro.Core.Ref.simulates_budgetFinalAussage, 14522843950074329235),
  (`Gabbro.Core.Ref.simulates_budgetsMetAussage, 8360358130490202293),
  (`Gabbro.Core.Ref.simulates_raceFreeAussage, 16905936502228191219),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 11860518832447133114),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Ref.elapsed_prefix_leAussage, 11791453882678500641),
  (`Gabbro.Core.Ref.elapsed_step_leAussage, 5105611514168098983),
  (`Gabbro.Core.Ref.Realization.Correct, 16154317151315780716),
  (`Gabbro.Core.Goal.GabbroGoal, 15473432307685911691),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 10885817100818989866),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 13118385019327147763),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 5827081214054280153),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 8599661350698432535),
]

end Gabbro.Core.Waechter
