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
  (`Gabbro.Core.Base.Impl.LocalToRefAussage, 2418683576645341568),
  (`Gabbro.Core.Base.Impl.BaseSystemSatisfiableAussage, 10510771880547741832),
  (`Gabbro.Core.Katalog.Rows.RiscV.Lowering.LowerRiscVMixErfuellbarAussage, 10915609248765986225),
  (`Gabbro.Core.Base.Impl.ToRefCompatAussage, 4621247364099100398),
  (`Gabbro.Core.Base.Impl.AskToRefAussage, 14859357695363771432),
  (`Gabbro.Core.Base.Impl.AskErrorIffAussage, 4470263778651770556),
  (`Gabbro.Core.Base.Impl.ConsumeToctouAussage, 2447186173182123418),
  (`Gabbro.Core.Base.Impl.AskFrameAussage, 7236713385876441151),
  (`Gabbro.Core.Base.Impl.ChannelToRefAussage, 6941734623064573147),
  (`Gabbro.Core.Base.Impl.ChannelErrorIffAussage, 5389559840831264914),
  (`Gabbro.Core.Base.Impl.ChannelFrameAussage, 1098713537506502084),
  (`Gabbro.Core.Base.Impl.DeviceErrorIffAussage, 7789431867352641220),
  (`Gabbro.Core.Base.Impl.DeviceToRefAussage, 7853332537968689530),
  (`Gabbro.Core.Base.Impl.DeviceFrameAussage, 16964226255025375533),
  (`Gabbro.Core.Base.Impl.DeviceControlToRefAussage, 11648876578226907968),
  (`Gabbro.Core.Base.Impl.TransitionToRefAussage, 16423034524926736984),
  (`Gabbro.Core.Base.Impl.DeviceControlErrorIffAussage, 3256501914535750826),
  (`Gabbro.Core.Base.Impl.DeviceControlFrameAussage, 6248914435222873460),
  (`Gabbro.Core.Base.Impl.ExternalSatisfiableAussage, 18026531136475545164),
  (`Gabbro.Core.Linken.EintritteImModulAussage, 12781734665664018129),
  (`Gabbro.Core.Linken.EintrittAmSegmentStartAussage, 13119344677292919710),
  (`Gabbro.Core.Base.Impl.Group.InvisibleAussage, 4471001834707860317),
  (`Gabbro.Core.Base.Impl.Group.ClockReadAussage, 7305450389596429869),
  (`Gabbro.Core.Base.Impl.Group.ProtectedReadAussage, 13815982698368958501),
  (`Gabbro.Core.Base.Impl.Group.PersistAussage, 16748256362666490671),
  (`Gabbro.Core.Base.Impl.Group.SuspendSystemAussage, 4590822828491592140),
  (`Gabbro.Core.Base.Impl.Group.SuspendCoreAussage, 8960523964095892301),
  (`Gabbro.Core.Base.Impl.Group.ResumeArrivalAussage, 14650016288386411980),
  (`Gabbro.Core.Base.Impl.Group.LaneAussage, 4014697070346793060),
  (`Gabbro.Core.Base.Impl.Group.BarrierAussage, 4934230328494160827),
  (`Gabbro.Core.Base.Impl.Group.SpecialCellAussage, 15989711404227357653),
  (`Gabbro.Core.Base.Impl.Group.RedundantCompareAussage, 12140160387721464815),
  (`Gabbro.Core.Base.Impl.Group.BExternalPart3SatisfiableAussage, 15322440321342711533),
  (`Gabbro.Core.Base.Impl.Group.BExternalPart3FilledAussage, 13098378374713612004),
  (`Gabbro.Core.Base.Impl.Group.ExternalGroupToRefAussage, 14000780179892501835),
  (`Gabbro.Core.Base.Impl.Group.ExternalGroupErrorIffAussage, 15258626260010369921),
  (`Gabbro.Core.Base.Impl.Group.ExternalGroupFrameAussage, 9338840479284717245),
  (`Gabbro.Core.Base.Impl.Group.ExternalGroupSatisfiableAussage, 6412168073460872528),
  (`Gabbro.Core.Base.Impl.Memory.MemoryGroupAussage, 4570826256705565037),
  (`Gabbro.Core.Base.Impl.LockAcquireAussage, 3660069667705477951),
  (`Gabbro.Core.Base.Impl.LockReleaseAussage, 9968387437202455387),
  (`Gabbro.Core.Base.Impl.WaitConditionAussage, 10989497670851237999),
  (`Gabbro.Core.Base.Impl.SpawnAussage, 3636261830368588835),
  (`Gabbro.Core.Base.Impl.JoinAussage, 1438557923262429846),
  (`Gabbro.Core.Base.Impl.ConcurrencySatisfiableAussage, 16289459092443016732)
]

end Gabbro.Core.Waechter
