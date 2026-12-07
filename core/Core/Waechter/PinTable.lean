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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 7853438895848775748),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 5253071845194101322),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 5053039520949856014),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 3259126151393176433),
  (`Gabbro.Core.Ref.ni_tiniAussage, 9824494726031187112),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 17113163490739601510),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 1732811523498595976),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 8721988212696914261),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 3537679169775311979),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 14084068265471753248),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 4646363552520913679),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 7324885112537324151),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 16730065307440862881),
]

end Gabbro.Core.Waechter
