module

public import Core.Ast.LowLevel.Accel.Raytrace.Obligations
public import Core.Ast.LowLevel.Accel.Raytrace.Lemmas

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Raytracing

open Gabbro.Core.Katalog

theorem rtDecl_print : RtDeclPrintAussage := by
  intro form tree
  exact rtDecl_production_print tree

theorem rtOp_print : RtOpPrintAussage := by
  intro form tree
  exact rtOp_production_print tree

theorem rtElaborate : RtElaborateAussage := by
  constructor
  · intro form tree scope slots helab
    cases tree with
    | decl name family geoms miss payload attrs maxDepth =>
        cases hd : scope.familyOf family with
        | none =>
            simp only [elaborateRtDecl, hd] at helab
            cases helab
        | some fam =>
            cases hg : elaborateGeoms scope geoms with
            | none =>
                simp only [elaborateRtDecl, hd, hg] at helab
                cases helab
            | some resolved =>
                cases hm : scope.program miss with
                | none =>
                    simp only [elaborateRtDecl, hd, hg, hm] at helab
                    cases helab
                | some missSlot =>
                    cases hp : scope.program payload with
                    | none =>
                        simp only [elaborateRtDecl, hd, hg, hm, hp] at helab
                        cases helab
                    | some payloadSlot =>
                        cases ha : scope.program attrs with
                        | none =>
                            simp only [elaborateRtDecl, hd, hg, hm, hp, ha] at helab
                            cases helab
                        | some attrsSlot =>
                            simp only [elaborateRtDecl, hd, hg, hm, hp, ha] at helab
                            cases helab
                            exact ⟨fam, hd, rfl, rfl⟩
  · intro form tree scope op helab
    cases tree with
    | buildBlas target source kind compact allowRefit hasOpacity hasDisplacement elseHandler =>
        cases ht : scope.program target with
        | none =>
            simp only [elaborateRtOp, ht] at helab
            cases helab
        | some t =>
            cases hs : scope.program source with
            | none =>
                simp only [elaborateRtOp, ht, hs] at helab
                cases helab
            | some s =>
                cases hh : scope.handler elseHandler with
                | none =>
                    simp only [elaborateRtOp, ht, hs, hh] at helab
                    cases helab
                | some h =>
                    simp only [elaborateRtOp, ht, hs, hh] at helab
                    cases helab
                    exact ⟨t, s, h, ht, hs, hh, rfl⟩
    | buildTlas target instances elseHandler =>
        cases ht : scope.program target with
        | none =>
            simp only [elaborateRtOp, ht] at helab
            cases helab
        | some t =>
            cases hi : elaborateInstances scope instances with
            | none =>
                simp only [elaborateRtOp, ht, hi] at helab
                cases helab
            | some resolved =>
                cases hh : scope.handler elseHandler with
                | none =>
                    simp only [elaborateRtOp, ht, hi, hh] at helab
                    cases helab
                | some h =>
                    simp only [elaborateRtOp, ht, hi, hh] at helab
                    cases helab
                    exact ⟨t, resolved, h, ht, hi, hh, rfl⟩
    | refit target source elseHandler =>
        cases ht : scope.program target with
        | none =>
            simp only [elaborateRtOp, ht] at helab
            cases helab
        | some t =>
            cases hs : scope.program source with
            | none =>
                simp only [elaborateRtOp, ht, hs] at helab
                cases helab
            | some s =>
                cases hh : scope.handler elseHandler with
                | none =>
                    simp only [elaborateRtOp, ht, hs, hh] at helab
                    cases helab
                | some h =>
                    simp only [elaborateRtOp, ht, hs, hh] at helab
                    cases helab
                    exact ⟨t, s, h, ht, hs, hh, rfl⟩
    | trace pipeline tlas ray payload mask elseHandler =>
        cases hp : scope.program pipeline with
        | none =>
            simp only [elaborateRtOp, hp] at helab
            cases helab
        | some p =>
            cases ht : scope.program tlas with
            | none =>
                simp only [elaborateRtOp, hp, ht] at helab
                cases helab
            | some t =>
                cases hr : scope.program ray with
                | none =>
                    simp only [elaborateRtOp, hp, ht, hr] at helab
                    cases helab
                | some r =>
                    cases hpl : scope.program payload with
                    | none =>
                        simp only [elaborateRtOp, hp, ht, hr, hpl] at helab
                        cases helab
                    | some pl =>
                        cases hh : scope.handler elseHandler with
                        | none =>
                            simp only [elaborateRtOp, hp, ht, hr, hpl, hh] at helab
                            cases helab
                        | some h =>
                            simp only [elaborateRtOp, hp, ht, hr, hpl, hh] at helab
                            cases helab
                            exact ⟨p, t, r, pl, h, hp, ht, hr, hpl, hh, rfl⟩
    | reorder keys hits elseHandler =>
        cases hk : scope.program keys with
        | none =>
            simp only [elaborateRtOp, hk] at helab
            cases helab
        | some k =>
            cases hhits : scope.program hits with
            | none =>
                simp only [elaborateRtOp, hk, hhits] at helab
                cases helab
            | some hs =>
                cases hh : scope.handler elseHandler with
                | none =>
                    simp only [elaborateRtOp, hk, hhits, hh] at helab
                    cases helab
                | some h =>
                    simp only [elaborateRtOp, hk, hhits, hh] at helab
                    cases helab
                    exact ⟨k, hs, h, hk, hhits, hh, rfl⟩

theorem rtDeclCheck : RtDeclCheckAussage := by
  constructor
  · intro family geoms payload attrs maxDepth h
    exact (declAdmissible_iff family geoms payload attrs maxDepth).1 h
  · intro family geoms payload attrs maxDepth h1 h2 h3 h4 h5
    exact (declAdmissible_iff family geoms payload attrs maxDepth).2
      ⟨h1, h2, h3, h4, h5⟩

theorem rtDepthBound : RtDepthBoundAussage := by
  constructor
  · intro state prog result handler next outcome hclaim hok heval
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
    cases hres : result with
    | ignore =>
        simp only [hres, Option.some.injEq] at heval
        rcases heval with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
    | accept =>
        simp only [hres, Option.some.injEq] at heval
        rcases heval with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
    | terminate =>
        simp only [hres, Option.some.injEq] at heval
        rcases heval with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
  · intro state prog result handler hdepth
    have hdec : decide (state.depth + 1 ≤ state.maxDepth) = false :=
      decide_eq_false_iff_not.mpr (by omega)
    have hb : bounceBudgetOk state true = false := by
      simp only [bounceBudgetOk, hdec, if_true, Bool.false_and]
    unfold executeHit
    cases hc : claimPayloadAdmissible state true with
    | true => simp only [hc, reduceCtorEq, if_false, hb, if_true]
    | false => simp only [hc, if_true]

theorem raytraceDepthRefused_erfuellbar : RtDepthRefusedErfuellbarAussage := by
  refine ⟨{ maxDepth := 2, depth := 2, budget := 1 }, 0, .accept, 99, by decide, by decide⟩

theorem rtCostBound : RtCostBoundAussage := by
  constructor
  · intro state prog isClosest result handler next outcome heval hchan
    unfold executeHit at heval
    cases hc : claimPayloadAdmissible state isClosest with
    | false =>
        simp only [hc, if_true] at heval
        cases heval
        simp only [RtOutcome.channel] at hchan
        cases hchan
    | true =>
        cases hb : bounceBudgetOk state isClosest with
        | false =>
            simp only [hc, reduceCtorEq, if_false, hb, if_true] at heval
            cases heval
            simp only [RtOutcome.channel] at hchan
            cases hchan
        | true =>
            simp only [hc, reduceCtorEq, if_false, hb, if_false] at heval
            cases hres : result with
            | ignore =>
                simp only [hres, Option.some.injEq] at heval
                rcases heval with ⟨rfl, rfl⟩
                rfl
            | accept =>
                simp only [hres, Option.some.injEq] at heval
                rcases heval with ⟨rfl, rfl⟩
                rfl
            | terminate =>
                simp only [hres, Option.some.injEq] at heval
                rcases heval with ⟨rfl, rfl⟩
                rfl
  · intro state prog isClosest result handler hcost
    have hdec : decide (state.cost + 1 ≤ state.budget) = false :=
      decide_eq_false_iff_not.mpr (by omega)
    have hb : bounceBudgetOk state isClosest = false := by
      cases isClosest <;>
        simp only [bounceBudgetOk, hdec, if_true, if_false,
          Bool.and_false, Bool.true_and]
    unfold executeHit
    cases hc : claimPayloadAdmissible state isClosest with
    | true => simp only [hc, reduceCtorEq, if_false, hb, if_true]
    | false => simp only [hc, if_true]

theorem raytraceCostRefused_erfuellbar : RtCostRefusedErfuellbarAussage := by
  refine ⟨{ cost := 5, budget := 5 }, 0, false, .accept, 99, by decide, by decide⟩

theorem rtPayloadLinear : RtPayloadLinearAussage := by
  constructor
  · intro state prog handler next outcome heval hchan
    have hc : claimPayloadAdmissible state false = false := rfl
    simp only [executeHit, hc, if_true] at heval
    cases heval
    simp only [RtOutcome.channel] at hchan
    cases hchan
  constructor
  · intro state prog handler
    have hc : claimPayloadAdmissible state false = false := rfl
    simp only [executeHit, hc, if_true]
  constructor
  · intro state prog handler next outcome hclaim hok heval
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
  constructor
  · intro state prog prog2 handler next outcome heval hchan
    have hw : next.writer = some prog := by
      unfold executeHit at heval
      cases hc : claimPayloadAdmissible state true with
      | false =>
          simp only [hc, if_true] at heval
          cases heval
          simp only [RtOutcome.channel] at hchan
          cases hchan
      | true =>
          cases hb : bounceBudgetOk state true with
          | false =>
              simp only [hc, reduceCtorEq, if_false, hb, if_true] at heval
              cases heval
              simp only [RtOutcome.channel] at hchan
              cases hchan
          | true =>
              simp only [hc, reduceCtorEq, if_false, hb, if_false,
                Option.some.injEq] at heval
              rcases heval with ⟨rfl, rfl⟩
              rfl
    have hclaim : claimPayloadAdmissible next true = false := by
      simp only [claimPayloadAdmissible, hw, Option.isNone_some]
    constructor
    · exact hclaim
    · simp only [executeHit, hclaim, if_true]
  · intro state prog handler next outcome heval hchan
    rfl

theorem raytracePayloadRefused_erfuellbar : RtPayloadRefusedErfuellbarAussage := by
  refine ⟨{ cost := 0, budget := 1 }, 0, 99, by decide⟩

theorem rtHitKind : RtHitKindAussage :=
  ⟨hitKindOk_triangle, hitKindOk_sphere, hitKindOk_curve, hitKindOk_custom⟩

theorem raytraceHitKindRefused_erfuellbar : RtHitKindRefusedErfuellbarAussage := by
  constructor
  · exact ⟨some 0, none, some 1, by decide, by decide⟩
  · exact ⟨some 0, none, by decide⟩

theorem rtInstanceBuilt : RtInstanceBuiltAussage := by
  constructor
  · intro state tlas insts handler next outcome heval hchan
    unfold evaluateBuildTlas at heval
    cases hb : buildTlasAdmissible state tlas insts with
    | false =>
        simp only [hb, if_true] at heval
        cases heval
        simp only [RtOutcome.channel] at hchan
        cases hchan
    | true =>
        simp only [hb, reduceCtorEq, if_false] at heval
        cases heval
        exact ((buildTlasAdmissible_iff state tlas insts).1 hb).2
  · intro state tlas insts handler entry hmem hnot
    have hallFalse : allInstancesBuilt state insts = false := by
      cases h : allInstancesBuilt state insts with
      | true =>
          exact (hnot (((allInstancesBuilt_iff state insts).1 h) entry hmem)).elim
      | false => rfl
    have hab : buildTlasAdmissible state tlas insts = false := by
      simp only [buildTlasAdmissible, hallFalse, Bool.and_false]
    simp only [evaluateBuildTlas, hab, if_true]

theorem raytraceInstanceRefused_erfuellbar : RtInstanceRefusedErfuellbarAussage := by
  refine ⟨{ built := [10] }, 12, [(99, true, 1)], 99,
    ⟨(99, true, 1), by decide, by decide⟩, by decide⟩

theorem rtRefit : RtRefitAussage := by
  constructor
  · intro state target source handler next outcome heval hchan
    unfold evaluateRefit at heval
    cases hb : refitAdmissible state target with
    | false =>
        simp only [hb, if_true] at heval
        cases heval
        simp only [RtOutcome.channel] at hchan
        cases hchan
    | true =>
        simp only [hb, reduceCtorEq, if_false] at heval
        cases heval
        exact ⟨(refitAdmissible_iff state target).1 hb, rfl⟩
  · intro state target source handler hnot
    have hb : refitAdmissible state target = false := by
      simp only [refitAdmissible, decide_eq_false_iff_not]
      exact hnot
    simp only [evaluateRefit, hb, if_true]

theorem raytraceRefitRefused_erfuellbar : RtRefitRefusedErfuellbarAussage := by
  refine ⟨{ built := [10] }, 99, 20, 99, by decide, by decide⟩

theorem rtHardware : RtHardwareAussage := by
  refine ⟨amdRay_wellFormed, intelRtu_wellFormed, raytraceRows_grantRay, ?_, ?_⟩
  · intro geoms payload attrs maxDepth
    have hfalse : decide (rtNvidiaFamily ≠ rtNvidiaFamily) = false := by decide
    simp only [declAdmissible, hfalse, Bool.false_and]
  · intro state tlas
    have h0 : rtAmdFamily ≠ rtNvidiaFamily := by decide
    have h2 : rtVectorFamily ≠ rtNvidiaFamily := by decide
    have e0 : (({ state with family := rtAmdFamily } : RtState).family) = rtAmdFamily := rfl
    have e2 : (({ state with family := rtVectorFamily } : RtState).family) = rtVectorFamily := rfl
    have eb0 : (({ state with family := rtAmdFamily } : RtState).built) = state.built := rfl
    have eb2 : (({ state with family := rtVectorFamily } : RtState).built) = state.built := rfl
    have es0 : (({ state with family := rtAmdFamily } : RtState).stopped) = state.stopped := rfl
    have es2 : (({ state with family := rtVectorFamily } : RtState).stopped) = state.stopped := rfl
    constructor
    · simp only [traceAdmissible, e0, eb0, es0, decide_eq_true_eq]
      constructor
      · intro h
        exact ⟨h.1, h.2.1⟩
      · intro h
        exact ⟨h.1, h.2, h0⟩
    · simp only [traceAdmissible, e2, eb2, es2, decide_eq_true_eq]
      constructor
      · intro h
        exact ⟨h.1, h.2.1⟩
      · intro h
        exact ⟨h.1, h.2, h2⟩

theorem raytraceFamilyRefused_erfuellbar : RtFamilyRefusedErfuellbarAussage := by
  refine ⟨[], 4, 5, 2, by decide⟩

theorem rtReorderPerm : RtReorderPermAussage := by
  constructor
  · intro keys hits h
    exact rtReorderHits_perm keys hits ((reorderAdmissible_iff keys hits).1 h)
  · intro keys hits handler hne
    have hf : reorderAdmissible keys hits = false := by
      simp only [reorderAdmissible, decide_eq_false_iff_not]
      exact hne
    simp only [evaluateReorder, hf, if_true]

theorem raytraceReorderRefused_erfuellbar : RtReorderRefusedErfuellbarAussage := by
  refine ⟨[1], [7, 8], 99, by decide, by decide⟩

theorem rtSbtTyped : RtSbtTypedAussage := by
  intro geoms h entry hmem
  simp only [sbtFromDecl] at hmem
  exact sbtFromDeclAux_ok 0 geoms h entry hmem

theorem rtMemoryIsolation : RtMemoryIsolationAussage := by
  refine ⟨?_, ?_, ?_⟩
  · intro base lane1 lane2 hne heq
    simp only [rtLaneSlot] at heq
    omega
  · intro ended payload slot hmem
    induction payload with
    | nil => rfl
    | cons entry rest ih =>
        simp only [rtErasePayload, List.filter_cons]
        cases h : decide (entry.1 ∉ ended) with
        | true =>
            simp only [h, if_true, List.find?_cons]
            cases heq : entry.1 == slot with
            | false =>
                simp only [heq]
                exact ih
            | true =>
                simp only [heq]
                have hcon := decide_eq_true_eq.mp h
                have hentry : entry.1 = slot := beq_iff_eq.mp heq
                rw [hentry] at hcon
                exact (hcon hmem).elim
        | false =>
            exact ih
  · intro ended payload entry hmem hnot
    simp only [rtErasePayload, List.mem_filter]
    exact ⟨hmem, decide_eq_true_eq.mpr hnot⟩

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

end Gabbro.Core.Ast.LowLevel.Raytracing
