module

public import Core.Ast.LowLevel.Accel.Raytrace.Proofs

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Raytracing

theorem rtMissTerminate : RtMissTerminateAussage := by
  constructor
  · intro state prog handler next outcome hclaim hok hstop heval
    unfold executeHit at heval
    have hc : ¬ claimPayloadAdmissible state true = false := by
      intro hcon
      rw [hclaim] at hcon
      cases hcon
    have hb : ¬ bounceBudgetOk state true = false := by
      intro hcon
      rw [hok] at hcon
      cases hcon
    rw [if_neg hc, if_neg hb] at heval
    simp only [Option.some.injEq] at heval
    rcases heval with ⟨rfl, rfl⟩
    exact ⟨rfl, hstop⟩
  · intro state prog handler next outcome hok hclaim heval
    unfold executeHit at heval
    have hc : ¬ claimPayloadAdmissible state true = false := by
      intro hcon
      rw [hclaim] at hcon
      cases hcon
    have hb : ¬ bounceBudgetOk state true = false := by
      intro hcon
      rw [hok] at hcon
      cases hcon
    rw [if_neg hc, if_neg hb] at heval
    simp only [Option.some.injEq] at heval
    rcases heval with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

theorem rtNoHalt : RtNoHaltAussage := by
  intro outcome
  cases outcome <;> rfl

theorem raytracePathtracer_erfuellbar : RaytracePathtracerErfuellbarAussage := by
  refine ⟨{ family := 0, maxDepth := 2, budget := 2 },
    { family := 0, maxDepth := 2, budget := 2, built := [10],
      blasKind := [(10, .triangle)], compacted := [10] },
    { family := 0, maxDepth := 2, budget := 2, built := [11, 10],
      blasKind := [(11, .sphere), (10, .triangle)], compacted := [11, 10] },
    { family := 0, maxDepth := 2, budget := 2, built := [12, 11, 10],
      blasKind := [(11, .sphere), (10, .triangle)], compacted := [11, 10],
      instances := [⟨12, 10, true, 1⟩, ⟨12, 11, false, 1⟩] },
    { family := 0, maxDepth := 2, budget := 2, built := [12, 11, 10],
      blasKind := [(11, .sphere), (10, .triangle)], compacted := [11, 10],
      instances := [⟨12, 10, true, 1⟩, ⟨12, 11, false, 1⟩] },
    { family := 0, maxDepth := 2, budget := 2, built := [12, 11, 10],
      blasKind := [(11, .sphere), (10, .triangle)], compacted := [11, 10],
      instances := [⟨12, 10, true, 1⟩, ⟨12, 11, false, 1⟩],
      cost := 1, depth := 1, writer := some 0 },
    { family := 0, maxDepth := 2, budget := 2, built := [12, 11, 10],
      blasKind := [(11, .sphere), (10, .triangle)], compacted := [11, 10],
      instances := [⟨12, 10, true, 1⟩, ⟨12, 11, false, 1⟩],
      cost := 2, depth := 2, writer := some 0 },
    [2, 1],
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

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
