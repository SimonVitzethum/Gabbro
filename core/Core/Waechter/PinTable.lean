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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 4596560182946990917),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 3991076378801353876),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 13073366126363894862),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 5256407928090437549),
  (`Gabbro.Core.Ref.ni_tiniAussage, 18103762171777285408),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 6954440074262863955),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 9971293900528629256),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 12290127831714144760),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 1453084336562702019),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 7259139546235493165),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 754493067551940822),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 9726363562432220444),
  (`Gabbro.Core.Ref.stmtSchema, 5448050101849230835),
  (`Gabbro.Core.Waechter.registryPinRoot, 6768540281515983456),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 17762653506109067246),
]

end Gabbro.Core.Waechter
