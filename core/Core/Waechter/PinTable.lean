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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 10674434973021438126),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 4142344676303855734),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 416319468562335762),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 1608724528499080113),
  (`Gabbro.Core.Ref.ni_tiniAussage, 11925542313534810412),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 10618862095898469001),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 6370868633464802127),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 10254572899693519828),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 4637031780790155478),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 1051126112392409236),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 1386536978175206296),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 3974000625469660184),
  (`Gabbro.Core.Ref.stmtSchema, 5448050101849230835),
  (`Gabbro.Core.Waechter.registryPinRoot, 6768540281515983456),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 6348760322367894680),
]

end Gabbro.Core.Waechter
