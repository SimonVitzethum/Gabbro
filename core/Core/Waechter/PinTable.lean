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
  (`Gabbro.Core.Ref.leakFree_cleanAussage, 963855952943250839),
  (`Gabbro.Core.Ref.memorySafe_spatialAussage, 4573720870243734881),
  (`Gabbro.Core.Ref.memorySafe_temporalAussage, 15368290205902091055),
  (`Gabbro.Core.Ref.ni_not_runPrefixTiniAussage, 15775404895555022751),
  (`Gabbro.Core.Ref.ni_tiniAussage, 13457612873608539030),
  (`Gabbro.Core.Ref.prefix_take_min_eqAussage, 3353565354019291563),
  (`Gabbro.Core.Ref.raceFree_c11Aussage, 10986739957378144801),
  (`Gabbro.Core.Ref.toctouFree_noStaleAussage, 8323986987562937060),
  (`Gabbro.Core.Ref.atomicConflictNotRaceAussage, 3432843849650193514),
  (`Gabbro.Core.Goal.GabbroGoal, 4624498531481850039),
  (`Gabbro.Core.Axiomatic.NonVacuousB, 5548693448270199338),
  (`Gabbro.Core.Ref.RefNonEmptyStatement, 1272848064612153000),
  (`Gabbro.Core.Ref.RefNonEmptyStatement2, 16055401996737226695),
  (`Gabbro.Core.AB.ARunsAreBExecutionsAussage, 1417552372196931180),
  (`Gabbro.Core.Ref.stmtSchema, 5448050101849230835),
  (`Gabbro.Core.Waechter.registryPinRoot, 6768540281515983456),
  (`Gabbro.Core.Waechter.waechterConfigPinRoot, 16704584427211901319),
]

end Gabbro.Core.Waechter
