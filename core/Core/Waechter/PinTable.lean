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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 1353031420580004920),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 11871411504040344044),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 5925719519624658904),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 3259126151393176433),
  (`Gabbro.Core.Ref.ni_tiniAussage, 9824494726031187112),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 7611854361064034265),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 5408083689212488663),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 9420802665135542245),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 3537679169775311979),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 630491759367932692),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 11207031204147605647),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 15423795038177020995),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 2328419728374701198),
]

end Gabbro.Core.Waechter
