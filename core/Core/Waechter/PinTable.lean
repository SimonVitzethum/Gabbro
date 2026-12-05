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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 1932061581822824630),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 9058878062921091027),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 7225586117209429772),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 1676666329212566709),
  (`Gabbro.Core.Ref.ni_tiniAussage, 14747488663201888012),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 10198683995373041153),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 10748197340078869722),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 17107565479872975676),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 13876851139588416599),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 714312109559922791),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 17246521206759440958),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 11939391031611688059),
]

end Gabbro.Core.Waechter
