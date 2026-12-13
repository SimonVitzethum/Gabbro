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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 13650617773901710411),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 17089536699331873363),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 17457755541760492527),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 1559052442280602829),
  (`Gabbro.Core.Ref.ni_tiniAussage, 1141093045638392724),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 12239830764690611066),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 7681770048638016632),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 14941029880603411299),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 15571513987500124354),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 16527755083974080137),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 3729147973632894454),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 2561030131161793111),
  (`Gabbro.Core.Ref.stmtSchema, 6225050511447883958),
  (`Gabbro.Core.Waechter.registryPinRoot, 1950944581337511429),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 10174985020965902753),
]

end Gabbro.Core.Waechter
