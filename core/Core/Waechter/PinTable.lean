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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 16496423054097238553),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 7726667097193400352),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 1119577167191627716),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 5168573263980738873),
  (`Gabbro.Core.Ref.ni_tiniAussage, 16328921923278039152),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 15211399769411583826),
  (`Gabbro.Core.Ref.simulates_allStepsAussage, 9395825705189035692),
  (`Gabbro.Core.Ref.simulates_allStepsByAussage, 4570501976087314162),
  (`Gabbro.Core.Ref.simulates_budgetFinalAussage, 11560827711458485653),
  (`Gabbro.Core.Ref.simulates_budgetsMetAussage, 10333315519400973091),
  (`Gabbro.Core.Ref.simulates_raceFreeAussage, 15017326659767711909),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 5421744582535994865),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Ref.elapsed_prefix_leAussage, 11016214399363190815),
  (`Gabbro.Core.Ref.elapsed_step_leAussage, 17563596110858176377),
  (`Gabbro.Core.Ref.Realization.Correct, 9592916209689318969),
  (`Gabbro.Core.Goal.GabbroGoal, 9450164927812401008),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 12505741627389135781),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 14908709117830845835),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 8539668743306162554),
]

end Gabbro.Core.Waechter
