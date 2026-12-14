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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 13088494119938812383),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 14462573807498667741),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 15437745323725586326),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 5563962695711702207),
  (`Gabbro.Core.Ref.ni_tiniAussage, 14668743717159546542),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 5408445432864669481),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 4238697807865471256),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 12587160377174767742),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 7691802041530828041),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 8179950782711738147),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 5182495487683890494),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 12675587609283535574),
  (`Gabbro.Core.Ref.stmtSchema, 6225050511447883958),
  (`Gabbro.Core.Waechter.registryPinRoot, 1950944581337511429),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 14532177750831511219),
]

end Gabbro.Core.Waechter
