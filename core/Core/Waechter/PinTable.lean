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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 3548423484875666908),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 15667235618953372850),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 15892089565675857456),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 17239143556067492057),
  (`Gabbro.Core.Ref.ni_tiniAussage, 12196026028750132952),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 11386075319837320220),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 5275802440787349566),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 2408395304834445950),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 17080016245257372482),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 5599712607633157220),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 13056945461207949139),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 2989338269326378380),
  (`Gabbro.Core.Ref.stmtSchema, 5448050101849230835),
  (`Gabbro.Core.Waechter.registryPinRoot, 14414247723723739323),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 10556396545999230640),
]

end Gabbro.Core.Waechter
