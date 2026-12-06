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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 15271988130884152513),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 9506589622149086188),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 1252821178441297839),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 942787435924732178),
  (`Gabbro.Core.Ref.ni_tiniAussage, 1268563951641821487),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 16475871047730756938),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 9752244991046389975),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 17021057551698275636),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 4842091587498596697),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 9873194157597479341),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 3649456763179182651),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 18101240294909922291),
]

end Gabbro.Core.Waechter
