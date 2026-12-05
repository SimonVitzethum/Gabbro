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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 3805671187406135200),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 1336775188812680409),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 10357200253385055642),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 1676666329212566709),
  (`Gabbro.Core.Ref.ni_tiniAussage, 14747488663201888012),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 16969291988578260008),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 11599334894206731700),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 6184072495249467551),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 6856495064989785551),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 14975148797469042930),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 8903223151744027971),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 7531594662544581637),
]

end Gabbro.Core.Waechter
