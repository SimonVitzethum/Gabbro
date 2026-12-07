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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 2365485213292848615),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 16682133655012168609),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 16961418715031736069),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 3259126151393176433),
  (`Gabbro.Core.Ref.ni_tiniAussage, 9824494726031187112),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 992160282654160793),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 14858507035787569895),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 2459351199697795321),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 3537679169775311979),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 11021880079901592157),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 5902850940452337716),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 5198825547677038596),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 10250193378476946179),
]

end Gabbro.Core.Waechter
