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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 2580644876337690725),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 1847945113304855894),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 15684904200724333938),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 10247045180167062801),
  (`Gabbro.Core.Ref.ni_tiniAussage, 7491541345585567116),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 7189424453060592940),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 8886298501998187503),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 8929973739847498376),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 11546883829843703930),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 13279124208782511500),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 12118899742410284706),
  (`Gabbro.Core.AB.ARunsAreBExecutionsStatement, 9793502431983794390),
  (`Gabbro.Core.Ref.stmtSchema, 10093389543713900503),
  (`Gabbro.Core.Waechter.registryPinRoot, 2343336903959237856),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 16429553335010290153),
]

end Gabbro.Core.Waechter
