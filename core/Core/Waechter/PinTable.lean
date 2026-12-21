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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 15105375315129652020),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 2901117695854574424),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 8502624949734982704),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 3756936393946751493),
  (`Gabbro.Core.Ref.ni_tiniAussage, 8523937041497203516),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 12022120354615917515),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 2871247929837637889),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 3544787566696381405),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 8497185650960124695),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 9318344705429165678),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 1129564681918963474),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 4136438903218960892),
  (`Gabbro.Core.Ref.stmtSchema, 5448050101849230835),
  (`Gabbro.Core.Waechter.registryPinRoot, 6768540281515983456),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 3117898339800443909),
]

end Gabbro.Core.Waechter
