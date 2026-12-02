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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 16150295376339263880),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 4244401647544456717),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 2546306685359193987),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 11195653696512551115),
  (`Gabbro.Core.Ref.ni_tiniAussage, 17581684098548454450),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 15287031452155160249),
  (`Gabbro.Core.Ref.simulates_allStepsAussage, 4839489628611297639),
  (`Gabbro.Core.Ref.simulates_allStepsByAussage, 5706741825634358097),
  (`Gabbro.Core.Ref.simulates_budgetFinalAussage, 1613963246233725278),
  (`Gabbro.Core.Ref.simulates_budgetsMetAussage, 3087256762887996688),
  (`Gabbro.Core.Ref.simulates_raceFreeAussage, 603865767508257702),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 9989578343438543015),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Ref.elapsed_prefix_leAussage, 14140086399815405876),
  (`Gabbro.Core.Ref.elapsed_step_leAussage, 10928532646790898298),
  (`Gabbro.Core.Ref.Realization.Correct, 2127004453599862783),
  (`Gabbro.Core.Goal.GabbroGoal, 11039497769957299901),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 2904828112469593677),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 6002470465048546691),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 10844723452390630527),
]

end Gabbro.Core.Waechter
