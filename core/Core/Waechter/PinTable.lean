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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 9953729834254083753),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 7251571732472568705),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 13841092531584435791),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 14872324714554148751),
  (`Gabbro.Core.Ref.ni_tiniAussage, 7993495580215921234),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 12466047854538649144),
  (`Gabbro.Core.Ref.simulates_allStepsAussage, 15914053786890357846),
  (`Gabbro.Core.Ref.simulates_allStepsByAussage, 5312391137025935536),
  (`Gabbro.Core.Ref.simulates_budgetFinalAussage, 1061404569458930027),
  (`Gabbro.Core.Ref.simulates_budgetsMetAussage, 6409987312991199885),
  (`Gabbro.Core.Ref.simulates_raceFreeAussage, 18127995479804798123),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 5759405154580461068),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Ref.elapsed_prefix_leAussage, 12942162883041663345),
  (`Gabbro.Core.Ref.elapsed_step_leAussage, 11501202853828217463),
  (`Gabbro.Core.Ref.Realization.Correct, 8307334638982110148),
  (`Gabbro.Core.Goal.GabbroGoal, 3467033091385606211),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 4034633624428310782),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 6359821074969708860),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 17872276473668923695),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 17009039165395096756),
]

end Gabbro.Core.Waechter
