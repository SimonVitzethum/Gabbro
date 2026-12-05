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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 806645683046409105),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 5861483779214457157),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 3910899369674282034),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 1676666329212566709),
  (`Gabbro.Core.Ref.ni_tiniAussage, 14747488663201888012),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 5308337045770946255),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 10005278056968013277),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 1304308073367418924),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 3555388816786518235),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 7548823455373649383),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 17776962700264914110),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 90575998763180175),
]

end Gabbro.Core.Waechter
