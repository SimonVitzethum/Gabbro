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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 17132046548890503804),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 2991493256600726956),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 7084812520987974091),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 1676666329212566709),
  (`Gabbro.Core.Ref.ni_tiniAussage, 14747488663201888012),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 13155179717162422191),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 3334117543459726560),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 588211841915378601),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 3555388816786518235),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 16925764935233209350),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 17426613677807744381),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 3913562531085812366),
]

end Gabbro.Core.Waechter
