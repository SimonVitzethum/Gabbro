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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 3413114856635764708),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 6107955485397692987),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 16950139027276729264),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 1559052442280602829),
  (`Gabbro.Core.Ref.ni_tiniAussage, 1141093045638392724),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 7700188792281228637),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 3810261669826598787),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 15083443131360178046),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 17283181098649056981),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 8611562344930810973),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 2833139112032947311),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 3196491224877492897),
]

end Gabbro.Core.Waechter
