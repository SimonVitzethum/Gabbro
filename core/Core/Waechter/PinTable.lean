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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 14594466745999482682),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 5654740841848305617),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 17333008703028704327),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 8064705805031564690),
  (`Gabbro.Core.Ref.ni_tiniAussage, 16392871807379756127),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 4522963684094723921),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 11799507801862238988),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 13631060097820582929),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 15713369386247121877),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 15640331475857358916),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 7588016186478922374),
  (`Gabbro.Core.AB.ARunsAreBExecutionsStatement, 826734301908311665),
  (`Gabbro.Core.Ref.stmtSchema, 14015682032603673188),
  (`Gabbro.Core.Waechter.registryPinRoot, 14048619287937763568),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 16429553335010290153),
]

end Gabbro.Core.Waechter
