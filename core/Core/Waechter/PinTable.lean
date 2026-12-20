module
public meta import Lean
public meta import Core.Waechter.Table.PinTableAlt
public meta import Core.Waechter.Table.PinTableMid
public meta import Core.Waechter.Table.PinTableMid2
public meta import Core.Waechter.Table.PinTableMid3
public meta import Core.Waechter.Table.RegistryPinRoot

open Lean

namespace Gabbro.Core.Waechter

/-- The measured hash of every pinned definition, checked by `#check_core`. -/
public meta def pinTable : Array (Name × UInt64) := pinTableAlt ++ pinTableMid ++ pinTableMid2 ++ pinTableMid3 ++ 
#[
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 14141446809313214717),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 13438715514062206020),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 7077495358249662614),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 5256407928090437549),
  (`Gabbro.Core.Ref.ni_tiniAussage, 18103762171777285408),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 5077089102282862715),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 2396285447731060612),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 6408933531730603793),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 15404093460728388197),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 11969630930896252866),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 7607053334273544026),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 16429368708032091092),
  (`Gabbro.Core.Ref.stmtSchema, 5448050101849230835),
  (`Gabbro.Core.Waechter.registryPinRoot, 6768540281515983456),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 15573566359714121652),
]

end Gabbro.Core.Waechter
