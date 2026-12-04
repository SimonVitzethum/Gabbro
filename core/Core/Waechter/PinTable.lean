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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 12516421063169441072),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 11529060645823484162),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 4755732901514967464),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 8182182743710263582),
  (`Gabbro.Core.Ref.ni_tiniAussage, 777828250922852615),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 8146909925001650319),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 7164762086681494381),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 11552528502888628438),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 16665095804448527851),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 1160127579081898430),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 7372962899573635599),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 2628673109046289653),
]

end Gabbro.Core.Waechter
