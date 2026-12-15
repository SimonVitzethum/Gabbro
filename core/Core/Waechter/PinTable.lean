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
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 3396448511271984726),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 5563962695711702207),
  (`Gabbro.Core.Ref.ni_tiniAussage, 14668743717159546542),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 5408445432864669481),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 4238697807865471256),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 10278975440336112835),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 15408156110358738143),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 16647075589690217148),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 2332477480650337269),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 2429767310348239291),
  (`Gabbro.Core.Ref.stmtSchema, 5448050101849230835),
  (`Gabbro.Core.Waechter.registryPinRoot, 14414247723723739323),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 14221554860215702370),
]

end Gabbro.Core.Waechter
