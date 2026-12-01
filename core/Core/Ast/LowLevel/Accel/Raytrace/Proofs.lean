module

public import Core.Ast.LowLevel.Accel.Raytrace.Obligations
public import Core.Ast.LowLevel.Accel.Raytrace.Lemmas

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Raytracing

open Gabbro.Core.Katalog
open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.AccelDispatch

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
            | some decls =>
                cases hm : scope.body miss with
                | none =>
                    simp only [elaborateRtDecl, hd, hg, hm] at helab
                    cases helab
                | some missBody =>
                    simp only [elaborateRtDecl, hd, hg, hm] at helab
                    cases helab
                    exact ⟨fam, missBody, hd, hm, rfl, rfl, hg⟩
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
  · intro family geoms missBody h
    exact (declAdmissible_iff family geoms missBody).1 h
  · intro family geoms missBody h1 h2 h3 h4 h5
    exact (declAdmissible_iff family geoms missBody).2
      ⟨h1, h2, h3, h4, h5⟩

theorem rtDepthBound : RtDepthBoundAussage := by
  constructor
  · intro state geom body result handler next outcome hclaim hok heval hchan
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
    by_cases hres : result = .ignore
    · simp only [hres, eq_self_iff_true, if_true] at heval
      cases heval
      exact rfl
    · simp only [hres, if_false] at heval
      by_cases hres2 : result = .accept
      · simp only [hres2, eq_self_iff_true, if_true] at heval
        cases heval
        exact rfl
      · simp only [hres2, if_false] at heval
        cases heval
        exact rfl
  · intro state geom body result handler hdepth
    have hdec : decide (state.depth + (bodyTraceCalls body + 1) ≤
        declDepthBound state.geoms) = false :=
      decide_eq_false_iff_not.mpr (by omega)
    have hb : bounceBudgetOk state body true = false := by
      simp only [eq_self_iff_true, bounceBudgetOk, hdec, if_true, Bool.false_and]
    unfold executeHit
    cases hc : claimPayloadAdmissible state body true with
    | true => simp only [eq_self_iff_true, hc, reduceCtorEq, if_false, hb, if_true]
    | false => simp only [eq_self_iff_true, hc, if_true]

theorem raytraceDepthRefused_erfuellbar : RtDepthRefusedErfuellbarAussage := by
  have hGt : 1 + (bodyTraceCalls ([] : List RtGuardedOp) + 1) >
      declDepthBound [⟨.triangle, some [], none, none⟩] := by
    simp only [bodyTraceCalls, declDepthBound, geomDepthNeeds]
    omega
  exact ⟨{ geoms := [⟨.triangle, some [], none, none⟩], depth := 1, dispatch := { budget := 1 } }, 0, [], .accept, 99, hGt, rfl⟩

theorem rtCostBound : RtCostBoundAussage := by
  constructor
  · intro state geom body isClosest result handler next outcome heval hchan
    unfold executeHit at heval
    cases hc : claimPayloadAdmissible state body isClosest with
    | false =>
        simp only [eq_self_iff_true, hc, if_true] at heval
        cases heval
        simp only [RtOutcome.channel] at hchan
        cases hchan
    | true =>
        cases hb : bounceBudgetOk state body isClosest with
        | false =>
            simp only [eq_self_iff_true, hc, reduceCtorEq, if_false, hb, if_true] at heval
            cases heval
            simp only [RtOutcome.channel] at hchan
            cases hchan
        | true =>
            simp only [eq_self_iff_true, hc, reduceCtorEq, if_false, hb, if_false] at heval
            by_cases hres : result = .ignore
            · simp only [hres, eq_self_iff_true, if_true] at heval
              cases heval
              rfl
            · simp only [hres, if_false] at heval
              by_cases hres2 : result = .accept
              · simp only [hres2, eq_self_iff_true, if_true] at heval
                cases heval
                rfl
              · simp only [hres2, if_false] at heval
                cases heval
                rfl
  · intro state geom body isClosest result handler hcost
    have hdec : decide (state.cost + (bodyCost body + 1) ≤
        state.dispatch.budget) = false :=
      decide_eq_false_iff_not.mpr (by omega)
    have hb : bounceBudgetOk state body isClosest = false := by
      cases isClosest <;>
        simp only [eq_self_iff_true, bounceBudgetOk, hdec, if_true, if_false,
          Bool.and_false, Bool.true_and]
    unfold executeHit
    cases hc : claimPayloadAdmissible state body isClosest with
    | true => simp only [eq_self_iff_true, hc, reduceCtorEq, if_false, hb, if_true]
    | false => simp only [eq_self_iff_true, hc, if_true]

theorem raytraceCostRefused_erfuellbar : RtCostRefusedErfuellbarAussage := by
  have hGt : 5 + (bodyCost ([] : List RtGuardedOp) + 1) > 5 := by
    simp only [bodyCost, rtHitOpCost]
    omega
  exact ⟨{ cost := 5, dispatch := { budget := 5 } }, 0, [], false, .accept, 99,
    hGt, rfl⟩

theorem rtPayloadLinear : RtPayloadLinearAussage := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro state geom body handler next outcome heval hchan
    cases hw : bodyWritesPayload body with
    | true =>
        have hc : claimPayloadAdmissible state body false = false := by
          simp only [claimPayloadAdmissible, hw, Bool.not_true]
        simp only [eq_self_iff_true, executeHit, hc, if_true] at heval
        cases heval
        simp only [RtOutcome.channel] at hchan
        cases hchan
    | false =>
        have hc : claimPayloadAdmissible state body false = true := by
          simp only [claimPayloadAdmissible, hw, Bool.not_false]
        cases hb : bounceBudgetOk state body false with
        | false =>
            simp only [eq_self_iff_true, executeHit, hc, reduceCtorEq, if_false, hb, if_true] at heval
            cases heval
            simp only [RtOutcome.channel] at hchan
            cases hchan
        | true =>
            simp only [eq_self_iff_true, executeHit, hc, reduceCtorEq, if_false, hb, if_false] at heval
            cases heval
            simp only [hw, reduceCtorEq, if_false]
  · intro state geom body handler hwrites
    have hc : claimPayloadAdmissible state body false = false := by
      simp only [claimPayloadAdmissible, hwrites, Bool.not_true]
    simp only [eq_self_iff_true, executeHit, hc, if_true]
  · intro state geom body handler next outcome hclaim hok hwrites heval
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
    simp only [eq_self_iff_true, reduceCtorEq, if_false, if_true] at heval
    cases heval
    refine ⟨?_, rfl⟩
    simp only [hwrites, eq_self_iff_true, reduceCtorEq, if_true, if_false]
  · intro state geom body geom2 body2 handler next outcome hwrites heval hchan
      hclaim2 hok2 hwrites2
    have hw : next.writer = some geom := by
      unfold executeHit at heval
      cases hc1 : claimPayloadAdmissible state body true with
      | false =>
          simp only [eq_self_iff_true, hc1, if_true] at heval
          cases heval
          simp only [RtOutcome.channel] at hchan
          cases hchan
      | true =>
          cases hb1 : bounceBudgetOk state body true with
          | false =>
              simp only [eq_self_iff_true, hc1, reduceCtorEq, if_false, hb1, if_true] at heval
              cases heval
              simp only [RtOutcome.channel] at hchan
              cases hchan
          | true =>
              simp only [eq_self_iff_true, hc1, reduceCtorEq, if_false, hb1, if_false] at heval
              simp only [eq_self_iff_true, reduceCtorEq, if_false, if_true] at heval
              cases heval
              simp only [hwrites, eq_self_iff_true, reduceCtorEq, if_true, if_false]
    have hclaim : claimPayloadAdmissible next body2 true = false := by
      simp only [eq_self_iff_true, claimPayloadAdmissible, hwrites2, if_true, hw,
        Option.isNone_some]
    simp only [eq_self_iff_true, executeHit, hclaim, if_true]
  · intro state geom body handler next outcome hwrites heval hchan
    have hwnone : (releasePayload next).writer = none := rfl
    simp only [eq_self_iff_true, claimPayloadAdmissible, hwrites, if_true, hwnone,
      Option.isNone_none]

theorem raytracePayloadRefused_erfuellbar : RtPayloadRefusedErfuellbarAussage := by
  refine ⟨{}, 0, [⟨[], .payloadWrite⟩], 99, rfl, rfl⟩

theorem rtHitKind : RtHitKindAussage :=
  ⟨hitKindOk_triangle, hitKindOk_sphere, hitKindOk_curve, hitKindOk_custom⟩

theorem raytraceHitKindRefused_erfuellbar : RtHitKindRefusedErfuellbarAussage := by
  constructor
  · refine ⟨(some [] : Option (List RtGuardedOp)), none,
      (some [] : Option (List RtGuardedOp)), ?_, rfl⟩
    intro h
    cases h
  · exact ⟨some [], none, rfl⟩

theorem rtInstanceBuilt : RtInstanceBuiltAussage := by
  constructor
  · intro state tlas insts handler next outcome heval hchan
    unfold evaluateBuildTlas at heval
    cases hb : buildTlasAdmissible state tlas insts with
    | false =>
        simp only [eq_self_iff_true, hb, if_true] at heval
        cases heval
        simp only [RtOutcome.channel] at hchan
        cases hchan
    | true =>
        simp only [eq_self_iff_true, hb, reduceCtorEq, if_false] at heval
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
    simp only [eq_self_iff_true, evaluateBuildTlas, hab, if_true]

theorem raytraceInstanceRefused_erfuellbar : RtInstanceRefusedErfuellbarAussage := by
  refine ⟨{ built := [10] }, 12, [(99, true, 1)], 99,
    ⟨(99, true, 1), List.mem_singleton.mpr rfl, by simp only [List.mem_singleton]; omega⟩, rfl⟩

theorem rtRefit : RtRefitAussage := by
  constructor
  · intro state target source handler next outcome heval hchan
    unfold evaluateRefit at heval
    cases hb : refitAdmissible state target source with
    | false =>
        simp only [eq_self_iff_true, hb, if_true] at heval
        cases heval
        simp only [RtOutcome.channel] at hchan
        cases hchan
    | true =>
        simp only [eq_self_iff_true, hb, reduceCtorEq, if_false] at heval
        cases heval
        have htop := (refitAdmissible_iff state target source).1 hb
        exact ⟨htop.1, htop.2, rfl⟩
  · intro state target source handler hdisj
    cases hfind : blasSourceOf state target with
    | none =>
        simp only [eq_self_iff_true, evaluateRefit, refitAdmissible, hfind, if_true]
    | some recorded =>
        have hfalse : decide (target ∈ state.built ∧ recorded = source) = false := by
          cases hdisj with
          | inl hnot =>
              exact decide_eq_false_iff_not.mpr (fun h => hnot h.1)
          | inr hne =>
              exact decide_eq_false_iff_not.mpr
                (fun h => hne (h.2 ▸ hfind))
        simp only [eq_self_iff_true, evaluateRefit, refitAdmissible, hfind, hfalse, if_true]

theorem raytraceRefitRefused_erfuellbar : RtRefitRefusedErfuellbarAussage := by
  constructor
  · refine ⟨{ built := [10] }, 99, 20, 99, by simp only [List.mem_singleton]; omega, rfl⟩
  · have hSrc : blasSourceOf { built := [10], blasSource := [(10, 20)] } 10 = some 20 := rfl
    refine ⟨{ built := [10], blasSource := [(10, 20)] }, 10, 21, 99,
      List.mem_singleton.mpr rfl,
      by intro h; simp only [hSrc, Option.some.injEq] at h; omega, rfl⟩

theorem rtHardware : RtHardwareAussage := by
  refine ⟨amdRay_wellFormed, intelRtu_wellFormed, raytraceRows_grantRay, ?_, ?_⟩
  · intro geoms missBody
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
    have er0 : regionsHeld ({ state with family := rtAmdFamily } : RtState) = regionsHeld state := rfl
    have er2 : regionsHeld ({ state with family := rtVectorFamily } : RtState) = regionsHeld state := rfl
    constructor
    · simp only [traceAdmissible, e0, eb0, es0, er0, Bool.and_eq_true,
        decide_eq_true_eq]
      constructor
      · intro h
        exact ⟨h.1.1, h.1.2.1, h.2⟩
      · intro h
        exact ⟨⟨h.1, h.2.1, h0⟩, h.2.2⟩
    · simp only [traceAdmissible, e2, eb2, es2, er2, Bool.and_eq_true,
        decide_eq_true_eq]
      constructor
      · intro h
        exact ⟨h.1.1, h.1.2.1, h.2⟩
      · intro h
        exact ⟨⟨h.1, h.2.1, h2⟩, h.2.2⟩

theorem raytraceFamilyRefused_erfuellbar : RtFamilyRefusedErfuellbarAussage := by
  refine ⟨[], [], by decide⟩

theorem rtReorderPerm : RtReorderPermAussage := by
  constructor
  · intro keys hits h
    exact rtReorderHits_perm keys hits ((reorderAdmissible_iff keys hits).1 h)
  · intro keys hits handler hne
    have hf : reorderAdmissible keys hits = false := by
      simp only [reorderAdmissible, decide_eq_false_iff_not]
      exact hne
    simp only [eq_self_iff_true, evaluateReorder, hf, if_true]

theorem raytraceReorderRefused_erfuellbar : RtReorderRefusedErfuellbarAussage := by
  have h1 : ([1] : List Nat).length = 1 := rfl
  have h2 : ([7, 8] : List Nat).length = 2 := rfl
  refine ⟨[1], [7, 8], 99, by omega, rfl⟩

theorem rtSbtTyped : RtSbtTypedAussage := by
  intro geoms h entry hmem
  simp only [sbtFromDecl] at hmem
  exact sbtFromDeclAux_ok 0 geoms h entry hmem

end Gabbro.Core.Ast.LowLevel.Raytracing
