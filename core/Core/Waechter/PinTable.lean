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
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 10744506059871844657),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 11530673518217603884),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 16099488629894550158),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 18273856557653206278),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 16163705172632434444),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 6375323639384216548),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 1895056198874697725),
  (`Gabbro.Core.Ref.stmtSchema, 5448050101849230835),
  (`Gabbro.Core.Waechter.registryPinRoot, 6768540281515983456),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 13765368048568686379),
]

end Gabbro.Core.Waechter
