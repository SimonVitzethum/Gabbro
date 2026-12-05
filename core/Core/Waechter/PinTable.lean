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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 11005433265857495870),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 17852951352479067959),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 5913120787232217536),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 1676666329212566709),
  (`Gabbro.Core.Ref.ni_tiniAussage, 14747488663201888012),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 17172059239967892960),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 16986098340235941378),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 1951130605669300753),
  (`Gabbro.Core.IdealRun.IdealNonVacuous, 17874216004704607671),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 4587874531438382984),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 14343101528872719961),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 3893341829350160556),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 8568060984668924610),
]

end Gabbro.Core.Waechter
