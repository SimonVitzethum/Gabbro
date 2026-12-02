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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 5235599920606280632),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 14006629270027751021),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 5169924666600729065),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 5168573263980738873),
  (`Gabbro.Core.Ref.ni_tiniAussage, 16328921923278039152),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 826264688897007011),
  (`Gabbro.Core.Ref.simulates_allStepsAussage, 17421494746217347077),
  (`Gabbro.Core.Ref.simulates_allStepsByAussage, 236971664044742627),
  (`Gabbro.Core.Ref.simulates_budgetFinalAussage, 18291690754408528480),
  (`Gabbro.Core.Ref.simulates_budgetsMetAussage, 10137566894690457062),
  (`Gabbro.Core.Ref.simulates_raceFreeAussage, 3026371961698515376),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 14198066397033508628),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Ref.elapsed_prefix_leAussage, 16352383103399963730),
  (`Gabbro.Core.Ref.elapsed_step_leAussage, 15512052588254227636),
  (`Gabbro.Core.Ref.Realization.Correct, 17458168028064345217),
  (`Gabbro.Core.Goal.GabbroGoal, 17686668286071069791),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 10885817100818989866),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 3164654046689740348),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 12474213485189779909),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 1331515516018186135),
]

end Gabbro.Core.Waechter
