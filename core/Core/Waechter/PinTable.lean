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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 4193800813667873829),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 2393752392573489251),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 11888362434203672823),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 3259126151393176433),
  (`Gabbro.Core.Ref.ni_tiniAussage, 9824494726031187112),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 1667256063635961325),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 2803125839893016611),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 12259346803810153237),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 3537679169775311979),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 2432130126327765940),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 6499650556408846795),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 5383591516334644931),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 8868625755695286268),
]

end Gabbro.Core.Waechter
