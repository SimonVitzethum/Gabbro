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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 7853438895848775748),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 16181629075001187622),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 10997113974260590978),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 3259126151393176433),
  (`Gabbro.Core.Ref.ni_tiniAussage, 9824494726031187112),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 17113163490739601510),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 1732811523498595976),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 2909384667996751519),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 3537679169775311979),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 11021880079901592157),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 5196886849761719795),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 7787425525068390787),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 11905395580774607765),
]

end Gabbro.Core.Waechter
