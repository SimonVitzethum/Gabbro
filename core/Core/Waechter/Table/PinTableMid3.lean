module
public meta import Lean

open Lean

namespace Gabbro.Core.Waechter

/-- The second middle block of measured pin hashes; `pinTable` appends the newest block. -/
public meta def pinTableMid3 : Array (Name × UInt64) :=
#[
  (`Gabbro.Core.Ast.LowLevel.InterruptsOffAussage, 2624810172138009140),
  (`Gabbro.Core.Ast.LowLevel.PriorityAtLeastAussage, 16819515711377646447),
  (`Gabbro.Core.Ast.LowLevel.SendInterruptAussage, 6125671381468920922),
  (`Gabbro.Core.Ast.LowLevel.RouteLineAussage, 3247063142374267297),
  (`Gabbro.Core.Ast.LowLevel.TimerSetAussage, 14306021402466112187),
  (`Gabbro.Core.Ast.LowLevel.WatchAussage, 10652017743231773600),
  (`Gabbro.Core.Ast.LowLevel.DebugEntryAussage, 13615134139006556770),
  (`Gabbro.Core.Ast.LowLevel.StepAussage, 4508720440556169387),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderAussage, 18100370759768850585),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderBudgetAussage, 14724220905156788992),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderCompletionAussage, 6976786643163877067),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderCostRefusedAussage, 739598065358085868),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderCountsOnceAussage, 11709850363455720639),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderCountsOnceRefusedAussage, 11818898352182864273),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderCountsRefusedAussage, 11319660010412595015),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderDerivRefusedAussage, 16180413009238194398),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderElaborateAussage, 7423126894924667703),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderElseAussage, 7727621721161192192),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderFormAussage, 6804877988218025050),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderIndexInBoundsAussage, 8838383836100302775),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderIndexRefusedAussage, 11780620371758623673),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderMismatchRefusedAussage, 3264485072301065856),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderNoHaltAussage, 15257310267986472763),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderPrintAussage, 5798077830854295835),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderRowAussage, 4595962031636199820),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderRowCdnaGutAussage, 3064172856477572990),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderRowRdnaGutAussage, 10828431580808614633),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderRowSatisfiableAussage, 8158825650316071996),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderRowVendorRefusedAussage, 697779964436229895),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderRowXeGutAussage, 8122173055132304888),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderSatisfiableAussage, 16986932355505171686),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderTargetsRefusedAussage, 2579936779734721974),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderTargetsWrittenOnlyAussage, 2400203859899277372),
  (`Gabbro.Core.Ast.LowLevel.AccelRender.RenderVendorRefusedAussage, 9803542513103850418)
]

end Gabbro.Core.Waechter
