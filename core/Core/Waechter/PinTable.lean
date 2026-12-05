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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 1630023273584871832),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 1375026022930056360),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 3757783347786560583),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 1676666329212566709),
  (`Gabbro.Core.Ref.ni_tiniAussage, 14747488663201888012),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 611773605144727458),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 5131609878280651213),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 11554737917672485890),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 15628313630472059334),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 7157344072665844682),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 13305113749256976372),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 12210971342431266567),
]

end Gabbro.Core.Waechter
