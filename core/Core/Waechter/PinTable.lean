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
  (`Gabbro.Core.Ast.LowLevel.CounterStartAussage, 7993106187567346571),
  (`Gabbro.Core.Ast.LowLevel.PerfOverflowAussage, 5012685373616381478),
  (`Gabbro.Core.Ast.InternalState.NachfolgerPcSchnittAussage, 1637787066958081596),
  (`Gabbro.Core.Ast.LowLevel.Device.EnableDmaAussage, 11336060657494253820),
  (`Gabbro.Core.Ast.LowLevel.SharedSlot.SharedSlotAussage, 17035246187645781848),
  (`Gabbro.Core.Ast.LowLevel.ThreadSwitch.ThreadSwitchAussage, 9225882566855658713),
  (`Gabbro.Core.Ast.LowLevel.Backtrace.BacktraceAussage, 11775936715827701446),
  (`Gabbro.Core.Ast.LowLevel.ImagePrintAussage, 994178694630090473),
  (`Gabbro.Core.Ast.LowLevel.ImageLayoutAussage, 14819698101208304311),
  (`Gabbro.Core.Ast.LowLevel.ImageEntryTooLargeRefusedAussage, 2314375995111592218),
  (`Gabbro.Core.Ast.LowLevel.PlacementConditionAussage, 13573081083815996562),
  (`Gabbro.Core.Ast.LowLevel.PlacementDecisionAussage, 5157252481976485293),
  (`Gabbro.Core.Ast.LowLevel.PlacementRefusedAussage, 420130255397032261),
  (`Gabbro.Core.Ast.LowLevel.CodeValueProducerAussage, 10931235184157466170),
  (`Gabbro.Core.Ast.LowLevel.MakeExecutableAussage, 10364427684428665122),
  (`Gabbro.Core.Ast.LowLevel.MakeExecutableRefusedAussage, 16637184627596559164),
  (`Gabbro.Core.Ast.LowLevel.NoPublicationRefusedAussage, 9997026446379833846),
  (`Gabbro.Core.Ast.LowLevel.RevokeAliasesAussage, 4994280822569280953),
  (`Gabbro.Core.Ast.LowLevel.MakeExecutableFrameAussage, 12206308760897330668),
  (`Gabbro.Core.Ast.LowLevel.PublicationProtocolAussage, 15763212610632352240),
  (`Gabbro.Core.Ast.LowLevel.ImageMeaningAussage, 11138195007401926834),
  (`Gabbro.Core.Ast.LowLevel.ImageDeclSatisfiableAussage, 13686551595535025743),
  (`Gabbro.Core.Ast.LowLevel.ImageTooLargeSatisfiableAussage, 17272654842898403641),
  (`Gabbro.Core.Ast.LowLevel.PlacementSatisfiableAussage, 16910710405822984193),
  (`Gabbro.Core.Ast.LowLevel.PlacementRefusedSatisfiableAussage, 14548555629694191186),
  (`Gabbro.Core.Ast.LowLevel.MakeExecutableSatisfiableAussage, 9435375579608686685),
  (`Gabbro.Core.Ast.LowLevel.MakeExecutableRefusedSatisfiableAussage, 15393418666422950337),
  (`Gabbro.Core.Ast.LowLevel.ImageSatisfiableAussage, 18093328277615323244),
  (`Gabbro.Core.Ast.LowLevel.ImageAussage, 11746559286868857766),
  (`Gabbro.Core.Base.Impl.LocalToRefAussage, 10358283915705821164),
  (`Gabbro.Core.Base.Impl.BaseSystemSatisfiableAussage, 1320842287776810033),
  (`Gabbro.Core.Katalog.Rows.RiscV.Lowering.LowerRiscVMixErfuellbarAussage, 10915609248765986225),
  (`Gabbro.Core.Linken.EintritteImModulAussage, 12781734665664018129),
  (`Gabbro.Core.Linken.EintrittAmSegmentStartAussage, 13119344677292919710),
  (`Gabbro.Core.Base.Impl.Group.InvisibleAussage, 16328699103535614065),
  (`Gabbro.Core.Base.Impl.Group.ClockReadAussage, 2583508496147322746),
  (`Gabbro.Core.Base.Impl.Group.ProtectedReadAussage, 9770106815798959022),
  (`Gabbro.Core.Base.Impl.Group.PersistAussage, 15663313278525065035),
  (`Gabbro.Core.Base.Impl.Group.SuspendSystemAussage, 8879710763755551984),
  (`Gabbro.Core.Base.Impl.Group.SuspendCoreAussage, 5841840914938731441),
  (`Gabbro.Core.Base.Impl.Group.ResumeArrivalAussage, 4822988146094600552),
  (`Gabbro.Core.Base.Impl.Group.LaneAussage, 16610161188035134628),
  (`Gabbro.Core.Base.Impl.Group.BarrierAussage, 12538095213690723424),
  (`Gabbro.Core.Base.Impl.Group.SpecialCellAussage, 3193001862876000126),
  (`Gabbro.Core.Base.Impl.Group.RedundantCompareAussage, 6635781815771155691),
  (`Gabbro.Core.Base.Impl.Group.BExternalPart3SatisfiableAussage, 2591718081717398708),
  (`Gabbro.Core.Base.Impl.Group.BExternalPart3FilledAussage, 8329847822421029367),
  (`Gabbro.Core.Base.Impl.AllocToRefAussage, 13230734216275514304),
  (`Gabbro.Core.Base.Impl.AllocErrorIffAussage, 2088818533467018772),
  (`Gabbro.Core.Base.Impl.AllocFrameAussage, 1903851161234790480),
  (`Gabbro.Core.Base.Impl.SingleStepErrorIffAussage, 14248948668416336157),
  (`Gabbro.Core.Base.Impl.AccessToRefAussage, 17225552814170038521),
  (`Gabbro.Core.Base.Impl.AccessErrorIffAussage, 16704075100224154252),
  (`Gabbro.Core.Base.Impl.AccessFrameAussage, 8648014255892801306),
  (`Gabbro.Core.Base.Impl.WrapToRefAussage, 16304657263523279283),
  (`Gabbro.Core.Base.Impl.WrapErrorIffAussage, 1055186996456451244),
  (`Gabbro.Core.Base.Impl.WrapFrameAussage, 14122712912640522551),
  (`Gabbro.Core.Base.Impl.AttestToRefAussage, 7120116976592925183),
  (`Gabbro.Core.Base.Impl.AttestErrorIffAussage, 8826311962027914827),
  (`Gabbro.Core.Base.Impl.AttestFrameAussage, 3241316003984151342),
  (`Gabbro.Core.Base.Impl.SecurityGroupSatisfiableAussage, 15961928211703080501),
  (`Gabbro.Core.Base.Impl.Group.ExternalGroupToRefAussage, 1530008397734704473),
  (`Gabbro.Core.Base.Impl.Group.ExternalGroupErrorIffAussage, 1413881820007365358),
  (`Gabbro.Core.Base.Impl.Group.ExternalGroupFrameAussage, 16648007476985845070),
  (`Gabbro.Core.Base.Impl.Group.ExternalGroupSatisfiableAussage, 2118830599834541769),
  (`Gabbro.Core.Base.Impl.Memory.MemoryGroupAussage, 9302323004612006817),
  (`Gabbro.Core.Base.Impl.LockAcquireAussage, 1225973022004132944),
  (`Gabbro.Core.Base.Impl.LockReleaseAussage, 2177393019912256839),
  (`Gabbro.Core.Base.Impl.WaitConditionAussage, 18043895992179229277),
  (`Gabbro.Core.Base.Impl.SpawnAussage, 16504538546952074674),
  (`Gabbro.Core.Base.Impl.JoinAussage, 9915019054662670647),
  (`Gabbro.Core.Base.Impl.ConcurrencySatisfiableAussage, 4688146396600534733)
]

end Gabbro.Core.Waechter
