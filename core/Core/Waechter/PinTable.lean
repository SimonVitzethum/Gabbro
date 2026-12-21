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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 11155132143185103643),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 17511950651811090265),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 8102836371472930895),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 3438901016879947103),
  (`Gabbro.Core.Ref.ni_tiniAussage, 6922973717004410114),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 1288458708205665501),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 589579594147994896),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 15437546142922287498),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 11256319063346449250),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 6119299644112886480),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 12758135158314218327),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 2728743396647138013),
  (`Gabbro.Core.Ref.stmtSchema, 5448050101849230835),
  (`Gabbro.Core.Waechter.registryPinRoot, 6768540281515983456),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 6233406181238827042),
]

end Gabbro.Core.Waechter
