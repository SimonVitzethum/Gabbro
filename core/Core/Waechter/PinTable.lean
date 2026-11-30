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
  (`Gabbro.Core.Base.Impl.ToRefCompatAussage, 10671812016868244649),
  (`Gabbro.Core.Base.Impl.AskToRefAussage, 15330107400504732444),
  (`Gabbro.Core.Base.Impl.AskErrorIffAussage, 493482429448576477),
  (`Gabbro.Core.Base.Impl.ConsumeToctouAussage, 568445959800594307),
  (`Gabbro.Core.Base.Impl.AskFrameAussage, 8676481531533988230),
  (`Gabbro.Core.Base.Impl.ChannelToRefAussage, 15221669092592766644),
  (`Gabbro.Core.Base.Impl.ChannelErrorIffAussage, 16753259310972972031),
  (`Gabbro.Core.Base.Impl.ChannelFrameAussage, 908592151234837569),
  (`Gabbro.Core.Base.Impl.DeviceErrorIffAussage, 17761996975439925625),
  (`Gabbro.Core.Base.Impl.DeviceToRefAussage, 12181224915756112572),
  (`Gabbro.Core.Base.Impl.DeviceFrameAussage, 5958082542110055056),
  (`Gabbro.Core.Base.Impl.DeviceControlToRefAussage, 2942602667900024675),
  (`Gabbro.Core.Base.Impl.TransitionToRefAussage, 14993326737207422236),
  (`Gabbro.Core.Base.Impl.DeviceControlErrorIffAussage, 8904954867537909018),
  (`Gabbro.Core.Base.Impl.DeviceControlFrameAussage, 13702782360790130332),
  (`Gabbro.Core.Base.Impl.ExternalSatisfiableAussage, 645921618686843876),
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
