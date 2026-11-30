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
  (`Gabbro.Core.Ast.LowLevel.AssignVmDeviceMeaningAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.AssignVmDeviceFrameAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.AssignVmDeviceRefusalAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.AssignVmDeviceJointAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.GuestAssignElaboriertAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.GuestAssignRealisiertAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.guestAssignSurfaceSchema, 0),
  (`Gabbro.Core.Ast.LowLevel.guestAssignCoreSchema, 0),
  (`Gabbro.Core.Ast.LowLevel.CounterStartAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.PerfOverflowAussage, 0),
  (`Gabbro.Core.Ast.InternalState.NachfolgerPcSchnittAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.Device.EnableDmaAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.SharedSlot.SharedSlotAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.ThreadSwitch.ThreadSwitchAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.Backtrace.BacktraceAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.ImagePrintAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.ImageLayoutAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.ImageEntryTooLargeRefusedAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.PlacementConditionAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.PlacementDecisionAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.PlacementRefusedAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.CodeValueProducerAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.MakeExecutableAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.MakeExecutableRefusedAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.NoPublicationRefusedAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.RevokeAliasesAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.MakeExecutableFrameAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.PublicationProtocolAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.ImageMeaningAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.ImageDeclSatisfiableAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.ImageTooLargeSatisfiableAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.PlacementSatisfiableAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.PlacementRefusedSatisfiableAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.MakeExecutableSatisfiableAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.MakeExecutableRefusedSatisfiableAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.ImageSatisfiableAussage, 0),
  (`Gabbro.Core.Ast.LowLevel.ImageAussage, 0),
  (`Gabbro.Core.Base.Impl.LocalToRefAussage, 0),
  (`Gabbro.Core.Base.Impl.BaseSystemSatisfiableAussage, 0),
  (`Gabbro.Core.Katalog.Rows.RiscV.Lowering.LowerRiscVMixErfuellbarAussage, 0)
]

end Gabbro.Core.Waechter
