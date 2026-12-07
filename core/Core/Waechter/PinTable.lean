module
public meta import Lean
public meta import Core.Waechter.Table.PinTableAlt
public meta import Core.Waechter.Table.PinTableMid
public meta import Core.Waechter.Table.PinTableMid2
public meta import Core.Waechter.Table.PinTableMid3

open Lean

namespace Gabbro.Core.Waechter

/-- The measured hash of every pinned definition, checked by `#check_core`. -/
public meta def pinTable : Array (Name × UInt64) := pinTableAlt ++ pinTableMid ++ pinTableMid2 ++ pinTableMid3 ++ 
#[
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 18285509524622621328),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 3412680572846431168),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 3876179489522390059),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 942787435924732178),
  (`Gabbro.Core.Ref.ni_tiniAussage, 1268563951641821487),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 17610064842198585838),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 15161281516064119462),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 14164093774071749589),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 6432430583184222270),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 5414985016175961481),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 15884895715862328679),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 5476655366373975346),
]

end Gabbro.Core.Waechter
