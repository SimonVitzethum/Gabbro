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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 2754286413247151079),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 11070809522901673145),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 1656125532050458992),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 6895132409851968534),
  (`Gabbro.Core.Ref.ni_tiniAussage, 4359652165880967503),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 16801065968420843011),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 11755365308254101802),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 8965197429432694336),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 4018739364493980819),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 17633750015011864821),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 6840478656692851108),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 4906393220901434181),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 8866022803463181323),
]

end Gabbro.Core.Waechter
