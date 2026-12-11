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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 12464287821183067898),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 17813680735119425908),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 1630120040756346633),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 6895132409851968534),
  (`Gabbro.Core.Ref.ni_tiniAussage, 4359652165880967503),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 14480598540326033434),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 13434278664330634879),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 1089220671085543918),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 8283408733220425903),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 9461985106564512262),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 7085482507938470699),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 14575041822664295990),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 13717933623461753433),
]

end Gabbro.Core.Waechter
