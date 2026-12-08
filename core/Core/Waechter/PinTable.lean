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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 15041302937222106417),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 11339700461022115168),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 2640895896281788955),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 4654142695291812095),
  (`Gabbro.Core.Ref.ni_tiniAussage, 5215013420616460486),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 15936322114203384522),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 6917422125344074145),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 14876799194380928627),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 8283408733220425903),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 16927191816799854301),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 11789790350156244668),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 8948991676539150560),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 14265721962527401009),
]

end Gabbro.Core.Waechter
