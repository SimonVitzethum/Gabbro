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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 9269630322203327577),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 11620386095217574196),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 17721010185918008273),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 13879434605722923504),
  (`Gabbro.Core.Ref.ni_tiniAussage, 12664534893481435969),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 1024233743816391471),
  (`Gabbro.Core.Ref.simulates_allStepsAussage, 1971527393042859173),
  (`Gabbro.Core.Ref.simulates_allStepsByAussage, 8381507824700443719),
  (`Gabbro.Core.Ref.simulates_budgetFinalAussage, 18155771704061372556),
  (`Gabbro.Core.Ref.simulates_budgetsMetAussage, 14013672661684331874),
  (`Gabbro.Core.Ref.simulates_raceFreeAussage, 2525211041378876244),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 8999491898285794134),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 18262812882134642533),
  (`Gabbro.Core.Ref.elapsed_prefix_leAussage, 17538522685826969926),
  (`Gabbro.Core.Ref.elapsed_step_leAussage, 7559770594498074856),
  (`Gabbro.Core.Ref.Realization.Correct, 7888514145651091484),
  (`Gabbro.Core.Goal.GabbroGoal, 14189243089647665014),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 6429172221991954945),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 1962063669088475828),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 880374282423666488),
]

end Gabbro.Core.Waechter
