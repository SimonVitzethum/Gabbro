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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 4385220092487719978),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 3824965263169143687),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 16900865411106070204),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 12061723505750176924),
  (`Gabbro.Core.Ref.ni_tiniAussage, 7135950182620889453),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 16643688393369521944),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 17228195012731955006),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 11782440646276790186),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 18344097190962213496),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 17786286278782492776),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 11736344089974770287),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 16804187895334228991),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 1144228122786596567),
]

end Gabbro.Core.Waechter
