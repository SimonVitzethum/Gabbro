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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 4197076203544740691),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 6944035789601623481),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 1526384470382822640),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 10590967089117070016),
  (`Gabbro.Core.Ref.ni_tiniAussage, 14556283662064779589),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 5966459780596017561),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 5912889642097347229),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 2285886981884128225),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 14518879781652406465),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 4690415954350129696),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 8727753520869927627),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 6763850716837538069),
  (`Gabbro.Core.Ref.stmtSchema, 5448050101849230835),
  (`Gabbro.Core.Waechter.registryPinRoot, 6768540281515983456),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 13371306827669293771),
]

end Gabbro.Core.Waechter
