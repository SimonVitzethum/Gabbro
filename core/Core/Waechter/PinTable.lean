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
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 6268908758855628272),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 18023484751064646978),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 15628313630472059334),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 9534503182297175887),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 5863358829716030684),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 2616083550234093360),
]

end Gabbro.Core.Waechter
