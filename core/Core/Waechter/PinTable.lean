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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 13424845124012008874),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 1179519679551016158),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 11408304511378167152),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 13312567576900451361),
  (`Gabbro.Core.Ref.ni_tiniAussage, 3698860015641857612),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 4313553819820344183),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 643873909311334787),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 3325637394959042201),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 9425546139818818650),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 16583954074234999710),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 13943535351560127658),
  (`Gabbro.Core.AB.ARunsAreBExecutionsStatement, 16887615987986995096),
  (`Gabbro.Core.Ref.stmtSchema, 14015682032603673188),
  (`Gabbro.Core.Waechter.registryPinRoot, 14048619287937763568),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 11054574388267381052),
]

end Gabbro.Core.Waechter
