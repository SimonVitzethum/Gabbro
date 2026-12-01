module

public import Core.Ast.LowLevel.Accel.Raytrace.ProofsQueue

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Raytracing

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.AccelDispatch

theorem rtMissTerminate : RtMissTerminateAussage := by
  refine ⟨?_, ?_, ?_⟩
  · intro state handler next outcome hnowrite heval
    simp only [evaluateMiss, hnowrite, if_false, Option.some.injEq] at heval
    rcases heval with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · intro state geom body handler next outcome hclaim hok hstop heval
    unfold executeHit at heval
    have hc : ¬ claimPayloadAdmissible state body true = false := by
      intro hcon
      rw [hclaim] at hcon
      cases hcon
    have hb : ¬ bounceBudgetOk state body true = false := by
      intro hcon
      rw [hok] at hcon
      cases hcon
    rw [if_neg hc, if_neg hb] at heval
    simp only [Option.some.injEq] at heval
    rcases heval with ⟨rfl, rfl⟩
    exact ⟨rfl, hstop⟩
  · intro state geom body handler next outcome hok hclaim heval
    unfold executeHit at heval
    have hc : ¬ claimPayloadAdmissible state body true = false := by
      intro hcon
      rw [hclaim] at hcon
      cases hcon
    have hb : ¬ bounceBudgetOk state body true = false := by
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

/-- Witness bodies: the triangle closest-hit writes and releases without a
    nested bounce, its any-hit only reads attributes; the sphere
    closest-hit writes, bounces once and releases; the miss ends the
    traversal without writing. -/
private def witTriClosest : List RtGuardedOp :=
  [⟨[], .payloadWrite⟩, ⟨[], .release⟩]

private def witTriAny : List RtGuardedOp :=
  [⟨[], .attrRead⟩]

private def witSphClosest : List RtGuardedOp :=
  [⟨[], .payloadWrite⟩, ⟨[], .traceCall⟩, ⟨[], .release⟩]

private def witSphIntersect : List RtGuardedOp :=
  [⟨[], .attrRead⟩]

private def witMiss : List RtGuardedOp :=
  [⟨[], .ignore⟩]

private def witTriDecl : RtGeomDecl :=
  ⟨.triangle, some witTriClosest, some witTriAny, none⟩

private def witSphDecl : RtGeomDecl :=
  ⟨.sphere, some witSphClosest, none, some witSphIntersect⟩

private def witBvh : List AccelRegion :=
  [⟨.global, ⟨0, 256⟩, false, false⟩]

private def witPay : List AccelRegion :=
  [⟨.group, ⟨0, 64⟩, true, false⟩]

private def witS0 : RtState :=
  { family := 0, geoms := [witTriDecl, witSphDecl], missBody := witMiss,
    bvhRegions := witBvh, payloadRegions := witPay,
    dispatch := { budget := 20 } }

private def witS1 : RtState :=
  { advanceDispatch witS0 with built := 10 :: witS0.built,
    blasKind := (10, .triangle) :: witS0.blasKind,
    blasSource := (10, 20) :: witS0.blasSource }

private def witS2 : RtState :=
  { advanceDispatch witS1 with built := 11 :: witS1.built,
    blasKind := (11, .sphere) :: witS1.blasKind,
    blasSource := (11, 21) :: witS1.blasSource }

private def witS3 : RtState :=
  { advanceDispatch witS2 with built := 12 :: witS2.built,
    instances := [⟨12, 10, true, 1⟩, ⟨12, 11, false, 1⟩] ++ witS2.instances }

private def witS4 : RtState :=
  advanceDispatch witS3

private def witMid1 : RtState :=
  { witS4 with cost := witS4.cost + bodyCost witTriClosest + 1,
    depth := witS4.depth + (bodyTraceCalls witTriClosest + 1),
    writer := if bodyWritesPayload witTriClosest then some 0 else witS4.writer }

private def witAdv1 : RtState :=
  advanceDispatch witMid1

private def witEntry1 : DispatchEntry :=
  ⟨12, ⟨12, witAdv1.dispatch.layout⟩, ⟨12, witAdv1.dispatch.layout⟩,
    witAdv1.dispatch.pc⟩

private def witS5 : RtState :=
  { witAdv1 with dispatch := { witAdv1.dispatch with
      submitted := witEntry1 :: witMid1.dispatch.submitted } }

private def witS5r : RtState :=
  releasePayload witS5

private def witMid2 : RtState :=
  { witS5r with cost := witS5r.cost + bodyCost witSphClosest + 1,
    depth := witS5r.depth + (bodyTraceCalls witSphClosest + 1),
    writer := if bodyWritesPayload witSphClosest then some 1 else witS5r.writer }

private def witAdv2 : RtState :=
  advanceDispatch witMid2

private def witEntry2 : DispatchEntry :=
  ⟨12, ⟨12, witAdv2.dispatch.layout⟩, ⟨12, witAdv2.dispatch.layout⟩,
    witAdv2.dispatch.pc⟩

private def witS6 : RtState :=
  { witAdv2 with dispatch := { witAdv2.dispatch with
      submitted := witEntry2 :: witMid2.dispatch.submitted } }

private def witS6c : RtState :=
  { witS6 with dispatch := { witS6.dispatch with fenceValue := 6,
      completionAnswer := true, budget := 1 } }

private def witDone : RtState :=
  { advanceDispatch witS6c with dispatch :=
    { (advanceDispatch witS6c).dispatch with
      submitted :=
        witS6c.dispatch.submitted.filter (fun e => e.device != 12),
      completed := witEntry2 :: witS6c.dispatch.completed } }

theorem raytracePathtracer_erfuellbar : RaytracePathtracerErfuellbarAussage := by
  refine ⟨[witTriDecl, witSphDecl], witMiss,
    witS0, witS1, witS2, witS3, witS4, witS5, witS6, witDone, [2, 1],
    by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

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
    rtMemoryIsolation, rtCompletion, rtBudget, rtMissTerminate, rtNoHalt⟩

end Gabbro.Core.Ast.LowLevel.Raytracing
