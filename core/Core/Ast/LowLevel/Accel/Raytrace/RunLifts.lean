module

public import Core.Ast.LowLevel.Accel.Raytrace.ProofsQueue
public import Core.Ast.LowLevel.Accel.Raytrace.Proofs

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Raytracing

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.AccelDispatch

/-- One trace of a run: the TLAS, the geometry, the hit kind, the result,
    the mask and the refusal handler. -/
structure RtTraceOp where
  tlas : Nat
  geom : Nat
  isClosest : Bool
  result : RtHitResult
  mask : Nat
  handler : Nat
  deriving DecidableEq, Repr

/-- One trace step: the evaluation, or the refusal with an unchanged frame
    when the evaluator gives no answer. The evaluator always answers, so a
    run never gets stuck. -/
def rtTraceStep (s : RtState) (op : RtTraceOp) : RtState × RtOutcome :=
  match evaluateTrace s op.tlas op.geom op.isClosest op.result op.mask
    op.handler with
  | some (mid, out) => (mid, out)
  | none => (s, .elseChannel op.handler)

/-- A trace run: every trace with the frame before it, the operation, the
    frame after it and the outcome. -/
def rtRunTraces (s : RtState) : List RtTraceOp →
    List (RtState × RtTraceOp × RtState × RtOutcome)
  | [] => []
  | op :: rest =>
    (s, op, (rtTraceStep s op).1, (rtTraceStep s op).2) ::
      rtRunTraces (rtTraceStep s op).1 rest

/-- A step whose outcome is not a refusal comes from the evaluator. -/
theorem rtTraceStep_eval (s : RtState) (op : RtTraceOp) (mid : RtState)
    (out : RtOutcome) :
    rtTraceStep s op = (mid, out) → out.channel = none →
    evaluateTrace s op.tlas op.geom op.isClosest op.result op.mask
      op.handler = some (mid, out) := by
  intro hstep hchan
  cases hev : evaluateTrace s op.tlas op.geom op.isClosest op.result op.mask
    op.handler with
  | none =>
      simp only [rtTraceStep, hev] at hstep
      cases hstep
      simp only [RtOutcome.channel] at hchan
      cases hchan
  | some res =>
      rcases res with ⟨mid', out'⟩
      simp only [rtTraceStep, hev] at hstep
      exact congrArg some hstep

/-- Recursion depth in every run: every non-refused closest-hit bounce of
    every trace run grows the depth by its body-derived trace calls plus
    the bounce itself. This lifts the checker statement to every run of
    the execution. -/
def RtDepthBoundRunAussage : Prop :=
  ∀ (s : RtState) (ops : List RtTraceOp) (pre : RtState) (op : RtTraceOp)
    (mid : RtState) (out : RtOutcome),
    (pre, op, mid, out) ∈ rtRunTraces s ops → out.channel = none →
    op.isClosest = true →
    ∀ (decl : RtGeomDecl) (body : List RtGuardedOp),
      pre.geoms[op.geom]? = some decl → decl.closest = some body →
      claimPayloadAdmissible pre body true = true →
      bounceBudgetOk pre body true = true →
      mid.depth = pre.depth + (bodyTraceCalls body + 1)

theorem rtDepthBound_run : RtDepthBoundRunAussage := by
  intro s ops
  induction ops generalizing s with
  | nil =>
      intro pre op mid out hmem hchan hclose decl body hGet hBody hclaim
        hok
      simp only [rtRunTraces] at hmem
      exact (List.not_mem_nil hmem).elim
  | cons head rest ih =>
      intro pre op mid out hmem hchan hclose decl body hGet hBody hclaim
        hok
      have hstep : rtTraceStep s head =
          ((rtTraceStep s head).1, (rtTraceStep s head).2) := by
        generalize rtTraceStep s head = p
        cases p
        rfl
      have hunfold : rtRunTraces s (head :: rest) =
          (s, head, (rtTraceStep s head).1, (rtTraceStep s head).2) ::
            rtRunTraces (rtTraceStep s head).1 rest := by
        simp only [rtRunTraces]
      rw [hunfold] at hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · simp only [Prod.mk.injEq] at hhead
        have hpre : pre = s := hhead.1
        have hop : op = head := hhead.2.1
        have hmid : mid = (rtTraceStep s head).1 := hhead.2.2.1
        have hout : out = (rtTraceStep s head).2 := hhead.2.2.2
        subst hpre; subst hop; subst hmid; subst hout
        have hev := rtTraceStep_eval s head (rtTraceStep s head).1
          (rtTraceStep s head).2 hstep hchan
        cases hAdm : traceAdmissible s head.tlas with
        | false =>
            simp only [evaluateTrace, eq_self_iff_true, hAdm, if_true] at hev
            injection hev with hev
            simp only [RtOutcome.channel] at hchan
            cases hchan
        | true =>
            have hCond : (traceAdmissible s head.tlas = false) = False := by
              simp only [hAdm, reduceCtorEq]
            simp only [evaluateTrace, hCond, if_false, hGet, hclose,
              hBody] at hev
            cases hex : executeHit s head.geom body true head.result
              head.handler with
            | none =>
                simp only [hex] at hev
                injection hev with hev
            | some res =>
                rcases res with ⟨mid', out'⟩
                simp only [hex] at hev
                cases hch : out'.channel with
                | some _ =>
                    simp only [hch] at hev
                    injection hev with hev
                    simp only [Prod.mk.injEq] at hev
                    have hout := hev.2
                    have hno : out'.channel = none := by
                      rw [hout]
                      exact hchan
                    rw [hch] at hno
                    cases hno
                | none =>
                    simp only [hch] at hev
                    injection hev with hev
                    simp only [Prod.mk.injEq] at hev
                    have hmid := hev.1
                    rw [←hmid]
                    exact (rtDepthBound).1 s head.geom body head.result
                      head.handler mid' out' hclaim hok hex hch
      · exact ih (rtTraceStep s head).1 pre op mid out htail hchan hclose
          decl body hGet hBody hclaim hok

/-- Memory isolation in every run: every non-refused trace of every run
    writes only into the held payload regions and reads only the held BVH
    regions. This lifts the checker statement to every run. -/
def RtMemoryIsolationRunAussage : Prop :=
  ∀ (s : RtState) (ops : List RtTraceOp) (pre : RtState) (op : RtTraceOp)
    (mid : RtState) (out : RtOutcome),
    (pre, op, mid, out) ∈ rtRunTraces s ops → out.channel = none →
    regionsHeld pre = true ∧
    (∀ region ∈ traceWrittenRegions pre, region < pre.payloadRegions.length) ∧
    (∀ region ∈ traceReadRegions pre, region < pre.bvhRegions.length)

theorem rtMemoryIsolation_run : RtMemoryIsolationRunAussage := by
  intro s ops
  induction ops generalizing s with
  | nil =>
      intro pre op mid out hmem hchan
      simp only [rtRunTraces] at hmem
      exact (List.not_mem_nil hmem).elim
  | cons head rest ih =>
      intro pre op mid out hmem hchan
      have hstep : rtTraceStep s head =
          ((rtTraceStep s head).1, (rtTraceStep s head).2) := by
        generalize rtTraceStep s head = p
        cases p
        rfl
      have hunfold : rtRunTraces s (head :: rest) =
          (s, head, (rtTraceStep s head).1, (rtTraceStep s head).2) ::
            rtRunTraces (rtTraceStep s head).1 rest := by
        simp only [rtRunTraces]
      rw [hunfold] at hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · simp only [Prod.mk.injEq] at hhead
        have hpre : pre = s := hhead.1
        have hop : op = head := hhead.2.1
        have hmid : mid = (rtTraceStep s head).1 := hhead.2.2.1
        have hout : out = (rtTraceStep s head).2 := hhead.2.2.2
        subst hpre; subst hop; subst hmid; subst hout
        have hev := rtTraceStep_eval s head (rtTraceStep s head).1
          (rtTraceStep s head).2 hstep hchan
        exact (rtMemoryIsolation).1 s head.tlas head.geom head.isClosest
          head.result head.mask head.handler (rtTraceStep s head).1
          (rtTraceStep s head).2 hev hchan
      · exact ih (rtTraceStep s head).1 pre op mid out htail hchan

private def rtWitnessDecl : RtGeomDecl := ⟨.triangle, some [], none, none⟩

private def rtWitnessRegion : AccelRegion :=
  ⟨.global, ⟨0, 64⟩, false, false⟩

private def rtWitnessState : RtState :=
  { dispatch := { budget := 5 }
    family := rtAmdFamily
    geoms := [rtWitnessDecl]
    bvhRegions := [rtWitnessRegion]
    payloadRegions := [rtWitnessRegion]
    built := [5] }

private def rtWitnessOp : RtTraceOp := ⟨5, 0, true, .accept, 0, 7⟩

private def rtRefusedState : RtState := {}

/-- An admitted trace runs: the witness bounce is admitted, takes its
    body-derived depth and stays within the shared budget. -/
def RtDepthBoundRunErfuellbarAussage : Prop :=
  ∃ (s : RtState) (op : RtTraceOp) (pre mid : RtState) (out : RtOutcome),
    (pre, op, mid, out) ∈ rtRunTraces s [op] ∧ out.channel = none ∧
    op.isClosest = true ∧
    mid.depth = pre.depth + (bodyTraceCalls [] + 1)

theorem rtDepthBoundRun_erfuellbar : RtDepthBoundRunErfuellbarAussage := by
  have hAdm : traceAdmissible rtWitnessState 5 = true := by decide
  have hGet : rtWitnessState.geoms[0]? = some rtWitnessDecl := rfl
  have hBody : rtWitnessDecl.closest = some [] := rfl
  have hClaim : claimPayloadAdmissible rtWitnessState [] true = true := rfl
  have hOk : bounceBudgetOk rtWitnessState [] true = true := by decide
  obtain ⟨mid, out, hev, hout, hdepth⟩ : ∃ mid out,
      evaluateTrace rtWitnessState 5 0 true .accept 0 7 = some (mid, out) ∧
      out = .hitAccepted 0 ∧
      mid.depth = rtWitnessState.depth + (bodyTraceCalls [] + 1) :=
    ⟨_, _, by
      simp only [evaluateTrace, hAdm, reduceCtorEq, if_false, hGet, hBody,
        executeHit, hClaim, hOk, eq_self_iff_true, reduceCtorEq, if_false,
        if_true, RtOutcome.channel]
      rfl, by rfl, by rfl⟩
  have hstep : rtTraceStep rtWitnessState rtWitnessOp = (mid, out) := by
    simp only [rtTraceStep, rtWitnessOp, hev]
  have hrun : rtRunTraces rtWitnessState [rtWitnessOp] =
      [(rtWitnessState, rtWitnessOp, mid, out)] := by
    simp only [rtRunTraces, hstep]
  refine ⟨rtWitnessState, rtWitnessOp, rtWitnessState, mid, out, ?_, ?_,
    rfl, ?_⟩
  · rw [hrun]
    exact List.mem_cons.mpr (Or.inl rfl)
  · rw [hout]
    rfl
  · exact hdepth

/-- A trace without a built structure is refused in the run. -/
def RtDepthBoundRunRefusedAussage : Prop :=
  ∃ (s : RtState) (op : RtTraceOp) (pre mid : RtState) (out : RtOutcome),
    (pre, op, mid, out) ∈ rtRunTraces s [op] ∧ out.channel ≠ none

theorem rtDepthBoundRun_refused : RtDepthBoundRunRefusedAussage := by
  have hAdm : traceAdmissible rtRefusedState 5 = false := rfl
  obtain ⟨mid, hev⟩ : ∃ mid, evaluateTrace rtRefusedState 5 0 true .accept 0
      7 = some (mid, .elseChannel 7) :=
    ⟨_, by
      simp only [evaluateTrace, hAdm, if_true]
      rfl⟩
  have hstep : rtTraceStep rtRefusedState rtWitnessOp =
      (mid, .elseChannel 7) := by
    simp only [rtTraceStep, rtWitnessOp, hev]
  have hrun : rtRunTraces rtRefusedState [rtWitnessOp] =
      [(rtRefusedState, rtWitnessOp, mid, .elseChannel 7)] := by
    simp only [rtRunTraces, hstep]
  have hchan : (RtOutcome.elseChannel 7).channel ≠ none := by decide
  refine ⟨rtRefusedState, rtWitnessOp, rtRefusedState, mid, .elseChannel 7,
    ?_, hchan⟩
  · rw [hrun]
    exact List.mem_cons.mpr (Or.inl rfl)

/-- An admitted trace runs inside the held regions. -/
def RtMemoryIsolationRunErfuellbarAussage : Prop :=
  ∃ (s : RtState) (op : RtTraceOp) (pre mid : RtState) (out : RtOutcome),
    (pre, op, mid, out) ∈ rtRunTraces s [op] ∧ out.channel = none ∧
    regionsHeld pre = true

theorem rtMemoryIsolationRun_erfuellbar :
    RtMemoryIsolationRunErfuellbarAussage := by
  have hAdm : traceAdmissible rtWitnessState 5 = true := by decide
  have hGet : rtWitnessState.geoms[0]? = some rtWitnessDecl := rfl
  have hBody : rtWitnessDecl.closest = some [] := rfl
  have hClaim : claimPayloadAdmissible rtWitnessState [] true = true := rfl
  have hOk : bounceBudgetOk rtWitnessState [] true = true := by decide
  obtain ⟨mid, out, hev, hout, hdepth⟩ : ∃ mid out,
      evaluateTrace rtWitnessState 5 0 true .accept 0 7 = some (mid, out) ∧
      out = .hitAccepted 0 ∧
      mid.depth = rtWitnessState.depth + (bodyTraceCalls [] + 1) :=
    ⟨_, _, by
      simp only [evaluateTrace, hAdm, reduceCtorEq, if_false, hGet, hBody,
        executeHit, hClaim, hOk, eq_self_iff_true, reduceCtorEq, if_false,
        if_true, RtOutcome.channel]
      rfl, by rfl, by rfl⟩
  have hchan : out.channel = none := by
    rw [hout]
    rfl
  have hstep : rtTraceStep rtWitnessState rtWitnessOp = (mid, out) := by
    simp only [rtTraceStep, rtWitnessOp, hev]
  have hrun : rtRunTraces rtWitnessState [rtWitnessOp] =
      [(rtWitnessState, rtWitnessOp, mid, out)] := by
    simp only [rtRunTraces, hstep]
  refine ⟨rtWitnessState, rtWitnessOp, rtWitnessState, mid, out, ?_, hchan,
    ?_⟩
  · rw [hrun]
    exact List.mem_cons.mpr (Or.inl rfl)
  · have hprop := (rtMemoryIsolation).1 rtWitnessState 5 0 true .accept 0 7
      mid out hev hchan
    exact hprop.1

/-- The same refused trace holds no region fact in its run. -/
def RtMemoryIsolationRunRefusedAussage : Prop :=
  ∃ (s : RtState) (op : RtTraceOp) (pre mid : RtState) (out : RtOutcome),
    (pre, op, mid, out) ∈ rtRunTraces s [op] ∧ out.channel ≠ none

theorem rtMemoryIsolationRun_refused : RtMemoryIsolationRunRefusedAussage := by
  have hAdm : traceAdmissible rtRefusedState 5 = false := rfl
  obtain ⟨mid, hev⟩ : ∃ mid, evaluateTrace rtRefusedState 5 0 true .accept 0
      7 = some (mid, .elseChannel 7) :=
    ⟨_, by
      simp only [evaluateTrace, hAdm, if_true]
      rfl⟩
  have hstep : rtTraceStep rtRefusedState rtWitnessOp =
      (mid, .elseChannel 7) := by
    simp only [rtTraceStep, rtWitnessOp, hev]
  have hrun : rtRunTraces rtRefusedState [rtWitnessOp] =
      [(rtRefusedState, rtWitnessOp, mid, .elseChannel 7)] := by
    simp only [rtRunTraces, hstep]
  have hchan : (RtOutcome.elseChannel 7).channel ≠ none := by decide
  refine ⟨rtRefusedState, rtWitnessOp, rtRefusedState, mid, .elseChannel 7,
    ?_, hchan⟩
  · rw [hrun]
    exact List.mem_cons.mpr (Or.inl rfl)

end Gabbro.Core.Ast.LowLevel.Raytracing
