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
  (`Gabbro.Core.Ast.FutureOwnership.FutureOwnershipDoubleDischargeRejectedAussage, 363061889303447877),
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 590621588408857928),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 3407823685482632593),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 1181808423207715700),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 13879434605722923504),
  (`Gabbro.Core.Ref.ni_tiniAussage, 12664534893481435969),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 11813812524377360526),
  (`Gabbro.Core.Ref.simulates_allStepsAussage, 3087891142482823748),
  (`Gabbro.Core.Ref.simulates_allStepsByAussage, 8557565634604135310),
  (`Gabbro.Core.Ref.simulates_budgetFinalAussage, 17058988680383551865),
  (`Gabbro.Core.Ref.simulates_budgetsMetAussage, 5190407337266641111),
  (`Gabbro.Core.Ref.simulates_raceFreeAussage, 7224421147366921681),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 15768628406356027019),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 18262812882134642533),
  (`Gabbro.Core.Ref.elapsed_prefix_leAussage, 947160723784845651),
  (`Gabbro.Core.Ref.elapsed_step_leAussage, 6221676033675715581),
  (`Gabbro.Core.Ref.Realization.Correct, 6498919029149512958),
  (`Gabbro.Core.Goal.GabbroGoal, 9215309604146507571),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 6429172221991954945),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 14679434791119736383),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 1132160717252784448),
]

end Gabbro.Core.Waechter
