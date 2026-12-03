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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 12905623644849621871),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 17803106580032394110),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 7219615111822697470),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 17302437221845787393),
  (`Gabbro.Core.Ref.ni_tiniAussage, 6621003243334473116),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 5970452199408013987),
  (`Gabbro.Core.Ref.simulates_allStepsAussage, 3559811557751978953),
  (`Gabbro.Core.Ref.simulates_allStepsByAussage, 16710400367643072035),
  (`Gabbro.Core.Ref.simulates_budgetFinalAussage, 15771499834792212300),
  (`Gabbro.Core.Ref.simulates_budgetsMetAussage, 10524058903123409670),
  (`Gabbro.Core.Ref.simulates_raceFreeAussage, 5167452417216368212),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 7314602436918733013),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Ref.elapsed_prefix_leAussage, 9505020073973307774),
  (`Gabbro.Core.Ref.elapsed_step_leAussage, 2202279097199210484),
  (`Gabbro.Core.Ref.Realization.Correct, 11920347522616748020),
  (`Gabbro.Core.Goal.GabbroGoal, 15912300412993957334),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 8080265280029091870),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 15335148755777739736),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 12739135096682484732),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 7203519554364054348),
]

end Gabbro.Core.Waechter
