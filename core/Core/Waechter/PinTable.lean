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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 3504380407810457990),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 11304013200677041158),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 15513310851930074981),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 942787435924732178),
  (`Gabbro.Core.Ref.ni_tiniAussage, 1268563951641821487),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 711120885974376924),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 1491079393744722224),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 16888816633844350737),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 18157588531236589070),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 18126957883915683821),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 10220978529098009867),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 808579845941322601),
]

end Gabbro.Core.Waechter
