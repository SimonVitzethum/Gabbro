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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 14373465830953380689),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 13824277221866067384),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 4390628798573273075),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 3708990673334346717),
  (`Gabbro.Core.Ref.ni_tiniAussage, 1735952458085307472),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 11579079476048264215),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 9436959825338799929),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 17157679792008499828),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 18344097190962213496),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 13394493296799815365),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 7496181705451760216),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 4066026138530768192),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 9275161269112421936),
]

end Gabbro.Core.Waechter
