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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 9122344162744188419),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 12494486742094202502),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 3658124594551811834),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 5168573263980738873),
  (`Gabbro.Core.Ref.ni_tiniAussage, 16328921923278039152),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 8928547931049472636),
  (`Gabbro.Core.Ref.simulates_allStepsAussage, 13822589928111594666),
  (`Gabbro.Core.Ref.simulates_allStepsByAussage, 4563574178069279268),
  (`Gabbro.Core.Ref.simulates_budgetFinalAussage, 17271907042843792751),
  (`Gabbro.Core.Ref.simulates_budgetsMetAussage, 1080410994002351393),
  (`Gabbro.Core.Ref.simulates_raceFreeAussage, 8991746490642158727),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 13304707533854538551),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Ref.elapsed_prefix_leAussage, 10597302763704027773),
  (`Gabbro.Core.Ref.elapsed_step_leAussage, 12522145629649051347),
  (`Gabbro.Core.Ref.Realization.Correct, 8159860225347759543),
  (`Gabbro.Core.Goal.GabbroGoal, 3144432689095298544),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 12505741627389135781),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 8850672996077636829),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 6900863247438940844),
]

end Gabbro.Core.Waechter
