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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 362096044867236555),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 14527793671919849021),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 17298578323458561033),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 3259126151393176433),
  (`Gabbro.Core.Ref.ni_tiniAussage, 9824494726031187112),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 7534818600327459877),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 17295064782498109059),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 17808347354181476812),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 3537679169775311979),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 11021880079901592157),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 17310074068022410984),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 14041178054926142240),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 15267629135169035937),
]

end Gabbro.Core.Waechter
