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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 5061793215259378157),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 3985687212622976893),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 922894727450737121),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 1608724528499080113),
  (`Gabbro.Core.Ref.ni_tiniAussage, 11925542313534810412),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 8605311684924671391),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 11530673518217603884),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 16898627480857720986),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 17469347048985547763),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 10629355598795307430),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 2392076403289487406),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 17360483843357243863),
  (`Gabbro.Core.Ref.stmtSchema, 5448050101849230835),
  (`Gabbro.Core.Waechter.registryPinRoot, 6768540281515983456),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 8975032872626597872),
]

end Gabbro.Core.Waechter
