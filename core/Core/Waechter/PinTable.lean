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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 16657901163426693810),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 139845648870359319),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 16633883178090792211),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 5168573263980738873),
  (`Gabbro.Core.Ref.ni_tiniAussage, 16328921923278039152),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 5632593692861920209),
  (`Gabbro.Core.Ref.simulates_allStepsAussage, 12216246212927229255),
  (`Gabbro.Core.Ref.simulates_allStepsByAussage, 13961404869932226097),
  (`Gabbro.Core.Ref.simulates_budgetFinalAussage, 8709103718720914962),
  (`Gabbro.Core.Ref.simulates_budgetsMetAussage, 2615686053054633556),
  (`Gabbro.Core.Ref.simulates_raceFreeAussage, 16730455529225969058),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 5537920682466190606),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Ref.elapsed_prefix_leAussage, 6295041738998957088),
  (`Gabbro.Core.Ref.elapsed_step_leAussage, 7126466223505704966),
  (`Gabbro.Core.Ref.Realization.Correct, 4464132531618611510),
  (`Gabbro.Core.Goal.GabbroGoal, 6773424328764285198),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 12505741627389135781),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 12034849978680431952),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 17290824148199496489),
]

end Gabbro.Core.Waechter
