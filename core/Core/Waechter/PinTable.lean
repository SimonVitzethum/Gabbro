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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 14540961437499899100),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 8393394423779402288),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 8524639205356917940),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 1608724528499080113),
  (`Gabbro.Core.Ref.ni_tiniAussage, 11925542313534810412),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 8872309491057079115),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 4689125993342681729),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 11676071806232548738),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 3140754613527159255),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 16740121567856334630),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 4819434431441361010),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 17577939798248383759),
  (`Gabbro.Core.Ref.stmtSchema, 5448050101849230835),
  (`Gabbro.Core.Waechter.registryPinRoot, 6768540281515983456),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 234768244667208093),
]

end Gabbro.Core.Waechter
