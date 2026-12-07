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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 13643154190022366989),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 16818666950835786833),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 15811575016121516109),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 3259126151393176433),
  (`Gabbro.Core.Ref.ni_tiniAussage, 9824494726031187112),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 4903991905041584744),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 12256168194595528234),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 18255376324597327504),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 3537679169775311979),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 15885358356923677461),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 14340609349648172065),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 16771427411031425193),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 4223905320818971141),
]

end Gabbro.Core.Waechter
