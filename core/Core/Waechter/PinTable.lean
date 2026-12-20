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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 17007848814604720538),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 3357467416652157804),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 16008360455500493198),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 17239143556067492057),
  (`Gabbro.Core.Ref.ni_tiniAussage, 12196026028750132952),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 11273623709333680106),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 4764101670030210679),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 11503265846800764705),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 15419209382362591264),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 1443014282831267076),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 13202400364642486267),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 17707219408624491068),
  (`Gabbro.Core.Ref.stmtSchema, 5448050101849230835),
  (`Gabbro.Core.Waechter.registryPinRoot, 4764374414637854627),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 12997388486300813371),
]

end Gabbro.Core.Waechter
