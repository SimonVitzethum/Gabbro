module

public import Core.Ast.LowLevel.Accel.Raytrace.Proofs

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Raytracing

/-- The complete proved statement of the raytracing declaration and operation
    forms. Every statement is proved; none of them is a premise of acceptance.
    No raytracing interaction halts. -/
theorem raytraceForm_aussage : RtFormAussage :=
  ⟨rtDecl_print, rtOp_print, rtElaborate, raytracePathtracer_erfuellbar⟩

theorem raytrace_aussage : RtAussage :=
  ⟨raytraceForm_aussage, rtDeclCheck, rtDepthBound,
    raytraceDepthRefused_erfuellbar, rtCostBound,
    raytraceCostRefused_erfuellbar, rtPayloadLinear,
    raytracePayloadRefused_erfuellbar, rtHitKind,
    raytraceHitKindRefused_erfuellbar, rtInstanceBuilt,
    raytraceInstanceRefused_erfuellbar, rtRefit,
    raytraceRefitRefused_erfuellbar, rtHardware,
    raytraceFamilyRefused_erfuellbar, rtReorderPerm,
    raytraceReorderRefused_erfuellbar, rtSbtTyped,
    rtMemoryIsolation, rtMissTerminate, rtNoHalt⟩

end Gabbro.Core.Ast.LowLevel.Raytracing
