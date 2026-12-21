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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 13373589833751781690),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 17165482753848077459),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 11606537486990128287),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 13063604614109659650),
  (`Gabbro.Core.Ref.ni_tiniAussage, 16585014866359394871),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 8856811277638456759),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 1467541642435471424),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 16628503523601952229),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 15423669109461732634),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 1978969111502122717),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 17864612434724097065),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 5315786349608301994),
  (`Gabbro.Core.Ref.stmtSchema, 5448050101849230835),
  (`Gabbro.Core.Waechter.registryPinRoot, 6768540281515983456),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 7122439658511703425),
]

end Gabbro.Core.Waechter
