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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 3230130928295304447),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 954097578306510300),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 523698876920514560),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 16315647615910148160),
  (`Gabbro.Core.Ref.ni_tiniAussage, 12208552214009947513),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 6610420009519106900),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 7822208995287089700),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 11835842847383278644),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 4381463440089505124),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 1684882366146634046),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 6390164615225071147),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 8219295567957731586),
  (`Gabbro.Core.Ref.stmtSchema, 5448050101849230835),
  (`Gabbro.Core.Waechter.registryPinRoot, 6768540281515983456),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 2160040451881253707),
]

end Gabbro.Core.Waechter
