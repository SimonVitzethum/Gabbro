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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 4041812343910859997),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 1528230476801157170),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 5876519797964224179),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 1398406599664616729),
  (`Gabbro.Core.Ref.ni_tiniAussage, 1223311684202876376),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 18210889947664115254),
  (`Gabbro.Core.Ref.simulates_allStepsAussage, 16164066297013473880),
  (`Gabbro.Core.Ref.simulates_allStepsByAussage, 18397742438103592062),
  (`Gabbro.Core.Ref.simulates_budgetFinalAussage, 14584281294692213981),
  (`Gabbro.Core.Ref.simulates_budgetsMetAussage, 12040141449813536043),
  (`Gabbro.Core.Ref.simulates_raceFreeAussage, 3308471162078609573),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 12552546747415825548),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Ref.elapsed_prefix_leAussage, 17908553732187072607),
  (`Gabbro.Core.Ref.elapsed_step_leAussage, 6826864222024907497),
  (`Gabbro.Core.Ref.Realization.Correct, 13503442930327691648),
  (`Gabbro.Core.Goal.GabbroGoal, 12296538769073107819),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 10885817100818989866),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 14296491641778696405),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 18427457355498272093),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 2231110115371756427),
]

end Gabbro.Core.Waechter
