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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 10093977021154059128),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 3857658697500760192),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 11351918219170649504),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 7561204380706630592),
  (`Gabbro.Core.Ref.ni_tiniAussage, 12798458105941204617),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 16955426906690391527),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 5510732774975233852),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 2119428099058084365),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 3537679169775311979),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 11761601564141124763),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 7530363514673425540),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 12941014647928455795),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 12776939457503421989),
]

end Gabbro.Core.Waechter
