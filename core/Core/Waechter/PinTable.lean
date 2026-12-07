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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 6538476218227285149),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 12613619095575061415),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 4758668980894156651),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 3259126151393176433),
  (`Gabbro.Core.Ref.ni_tiniAussage, 9824494726031187112),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 698584261759313527),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 7646318053712310103),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 17059078873131702478),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 3537679169775311979),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 18392880282927157727),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 12805899696148812229),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 9569227368825783017),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 13753588689879387910),
]

end Gabbro.Core.Waechter
