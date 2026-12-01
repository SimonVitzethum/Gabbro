module

public import Core.Ast.LowLevel.Accel.Render.Proofs

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRender

open Gabbro.Core.Ast.LowLevel

/-- One draw of a run: the pipeline, the group count and the refusal
    handler. -/
structure RenderDrawOp where
  pipe : Nat
  groups : Nat
  handler : Nat
  deriving DecidableEq, Repr

/-- One geometry declaration of a run: the geometry and the handler. -/
structure RenderGeomOp where
  geom : Nat
  handler : Nat
  deriving DecidableEq, Repr

/-- One draw step: the evaluation, or the refusal with an unchanged frame
    when the evaluator gives no answer. The evaluator always answers, so a
    run never gets stuck. -/
def renderDrawStep (s : RenderState) (op : RenderDrawOp) :
    RenderState × RenderResult :=
  match evaluateDraw s op.pipe op.groups op.handler with
  | some (mid, r) => (mid, r)
  | none => (s, .elseRender op.handler)

/-- A draw run: every draw with the frame before it and the operation. -/
def renderRunDraws (s : RenderState) : List RenderDrawOp →
    List (RenderState × RenderDrawOp × RenderResult)
  | [] => []
  | op :: rest =>
    (s, op, (renderDrawStep s op).2) ::
      renderRunDraws (renderDrawStep s op).1 rest

/-- One geometry step: the evaluation, or the refusal with an unchanged
    frame. -/
def renderGeomStep (s : RenderState) (op : RenderGeomOp) :
    RenderState × RenderResult :=
  match evaluateGeometry s op.geom op.handler with
  | some (mid, r) => (mid, r)
  | none => (s, .elseRender op.handler)

/-- A geometry run: every declaration with the frame before it. -/
def renderRunGeoms (s : RenderState) : List RenderGeomOp →
    List (RenderState × RenderGeomOp × RenderResult)
  | [] => []
  | op :: rest =>
    (s, op, (renderGeomStep s op).2) ::
      renderRunGeoms (renderGeomStep s op).1 rest

/-- A step whose outcome is not a refusal comes from the evaluator. -/
theorem renderDrawStep_eval (s : RenderState) (op : RenderDrawOp)
    (mid : RenderState) (r : RenderResult) :
    renderDrawStep s op = (mid, r) → r.channel = none →
    evaluateDraw s op.pipe op.groups op.handler = some (mid, r) := by
  intro hstep hchan
  cases hev : evaluateDraw s op.pipe op.groups op.handler with
  | none =>
      simp only [renderDrawStep, hev] at hstep
      cases hstep
      simp only [RenderResult.channel] at hchan
      cases hchan
  | some res =>
      rcases res with ⟨mid', r'⟩
      simp only [renderDrawStep, hev] at hstep
      exact congrArg some hstep

/-- A geometry step whose outcome is not a refusal comes from the
    evaluator. -/
theorem renderGeomStep_eval (s : RenderState) (op : RenderGeomOp)
    (mid : RenderState) (r : RenderResult) :
    renderGeomStep s op = (mid, r) → r.channel = none →
    evaluateGeometry s op.geom op.handler = some (mid, r) := by
  intro hstep hchan
  cases hev : evaluateGeometry s op.geom op.handler with
  | none =>
      simp only [renderGeomStep, hev] at hstep
      cases hstep
      simp only [RenderResult.channel] at hchan
      cases hchan
  | some res =>
      rcases res with ⟨mid', r'⟩
      simp only [renderGeomStep, hev] at hstep
      exact congrArg some hstep

/-- A non-refused draw result is the submitted draw of the step's own
    pipeline and groups. -/
theorem renderDrawStep_submitted (s : RenderState) (op : RenderDrawOp)
    (mid : RenderState) (r : RenderResult) :
    renderDrawStep s op = (mid, r) → r.channel = none →
    r = .drawSubmitted op.pipe op.groups := by
  intro hstep hchan
  have hev := renderDrawStep_eval s op mid r hstep hchan
  simp only [evaluateDraw] at hev
  cases hAdm : drawAdmissible s op.pipe op.groups with
  | false =>
      simp only [hAdm, if_true] at hev
      cases hev
      simp only [RenderResult.channel] at hchan
      cases hchan
  | true =>
      simp only [hAdm, reduceCtorEq, if_false] at hev
      cases hev
      rfl

/-- A non-refused geometry result is the admitted geometry of the step's
    own index, and the step's geometry is admitted. -/
theorem renderGeomStep_admitted (s : RenderState) (op : RenderGeomOp)
    (mid : RenderState) (r : RenderResult) :
    renderGeomStep s op = (mid, r) → r.channel = none →
    r = .geometryOk op.geom ∧ geometryAdmissible s op.geom = true := by
  intro hstep hchan
  have hev := renderGeomStep_eval s op mid r hstep hchan
  simp only [evaluateGeometry] at hev
  cases hAdm : geometryAdmissible s op.geom with
  | false =>
      simp only [hAdm, if_true] at hev
      cases hev
      simp only [RenderResult.channel] at hchan
      cases hchan
  | true =>
      simp only [hAdm, reduceCtorEq, if_false] at hev
      cases hev
      exact ⟨rfl, rfl⟩

/-- In every draw run, every non-refused draw writes only into the held
    target regions: every written slot lies below the held region count.
    This lifts the checker statement to every run of the execution. -/
def RenderTargetsWrittenOnlyRunAussage : Prop :=
  ∀ (s : RenderState) (ops : List RenderDrawOp) (pre : RenderState)
    (op : RenderDrawOp) (r : RenderResult),
    (pre, op, r) ∈ renderRunDraws s ops → r.channel = none →
    ∃ pipe groups, r = .drawSubmitted pipe groups ∧
      targetsHeld pre pipe = true ∧
      ∀ region ∈ drawWrittenRegions pre pipe, region < pre.targetRegions.length

theorem renderTargetsWrittenOnly_run : RenderTargetsWrittenOnlyRunAussage := by
  intro s ops
  induction ops generalizing s with
  | nil =>
      intro pre op r hmem hchan
      simp only [renderRunDraws] at hmem
      exact (List.not_mem_nil hmem).elim
  | cons head rest ih =>
      intro pre op r hmem hchan
      have hstep : renderDrawStep s head =
          ((renderDrawStep s head).1, (renderDrawStep s head).2) := by
        generalize renderDrawStep s head = p
        cases p
        rfl
      have hunfold : renderRunDraws s (head :: rest) =
          (s, head, (renderDrawStep s head).2) ::
            renderRunDraws (renderDrawStep s head).1 rest := by
        simp only [renderRunDraws]
      rw [hunfold] at hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · simp only [Prod.mk.injEq] at hhead
        obtain ⟨⟨hpre, hop⟩, heqr⟩ := hhead
        subst hpre; subst hop; subst heqr
        have hev := renderDrawStep_eval s head (renderDrawStep s head).1
          (renderDrawStep s head).2 hstep hchan
        have hrsub := renderDrawStep_submitted s head
          (renderDrawStep s head).1 (renderDrawStep s head).2 hstep hchan
        have hprop := render_targetsWrittenOnly s head.pipe head.groups
          head.handler (renderDrawStep s head).1 (renderDrawStep s head).2
          hev hrsub
        exact ⟨head.pipe, head.groups, hrsub, hprop.1, hprop.2⟩
      · exact ih (renderDrawStep s head).1 pre op r htail hchan

/-- In every geometry run, every non-refused declaration reads only
    emitted vertices: each rasterizer index lies below the emitted vertex
    count derived from the same body. -/
def RenderIndexInBoundsRunAussage : Prop :=
  ∀ (s : RenderState) (ops : List RenderGeomOp) (pre : RenderState)
    (op : RenderGeomOp) (r : RenderResult),
    (pre, op, r) ∈ renderRunGeoms s ops → r.channel = none →
    ∃ g, r = .geometryOk g ∧
      geometryAdmissible pre op.geom = true ∧ op.geom = g ∧
      ∀ i ∈ rasterReads pre op.geom, i < rasterEmitted pre op.geom

theorem renderIndexInBounds_run : RenderIndexInBoundsRunAussage := by
  intro s ops
  induction ops generalizing s with
  | nil =>
      intro pre op r hmem hchan
      simp only [renderRunGeoms] at hmem
      exact (List.not_mem_nil hmem).elim
  | cons head rest ih =>
      intro pre op r hmem hchan
      have hstep : renderGeomStep s head =
          ((renderGeomStep s head).1, (renderGeomStep s head).2) := by
        generalize renderGeomStep s head = p
        cases p
        rfl
      have hunfold : renderRunGeoms s (head :: rest) =
          (s, head, (renderGeomStep s head).2) ::
            renderRunGeoms (renderGeomStep s head).1 rest := by
        simp only [renderRunGeoms]
      rw [hunfold] at hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · simp only [Prod.mk.injEq] at hhead
        obtain ⟨⟨hpre, hop⟩, heqr⟩ := hhead
        subst hpre; subst hop; subst heqr
        have hev := renderGeomStep_eval s head (renderGeomStep s head).1
          (renderGeomStep s head).2 hstep hchan
        have hsub := renderGeomStep_admitted s head (renderGeomStep s head).1
          (renderGeomStep s head).2 hstep hchan
        have hprop := render_indexInBounds s head.geom hsub.2
        exact ⟨head.geom, hsub.1, hsub.2, rfl, hprop⟩
      · exact ih (renderGeomStep s head).1 pre op r htail hchan

/-- In every geometry run, every non-refused declaration executes
    `mesh.counts` exactly once in group-uniform control flow. -/
def RenderCountsOnceRunAussage : Prop :=
  ∀ (s : RenderState) (ops : List RenderGeomOp) (pre : RenderState)
    (op : RenderGeomOp) (r : RenderResult),
    (pre, op, r) ∈ renderRunGeoms s ops → r.channel = none →
    ∀ (g : Nat) (decl : GeometryDecl),
      r = .geometryOk g → pre.geometries[op.geom]? = some decl →
      geometryAdmissible pre op.geom = true ∧ op.geom = g ∧
      bodyCountsCalls decl.body = 1 ∧ bodyCountsUniform decl.body = true

theorem renderCountsOnce_run : RenderCountsOnceRunAussage := by
  intro s ops
  induction ops generalizing s with
  | nil =>
      intro pre op r hmem hchan g decl hr hdecl
      simp only [renderRunGeoms] at hmem
      exact (List.not_mem_nil hmem).elim
  | cons head rest ih =>
      intro pre op r hmem hchan g decl hr hdecl
      have hstep : renderGeomStep s head =
          ((renderGeomStep s head).1, (renderGeomStep s head).2) := by
        generalize renderGeomStep s head = p
        cases p
        rfl
      have hunfold : renderRunGeoms s (head :: rest) =
          (s, head, (renderGeomStep s head).2) ::
            renderRunGeoms (renderGeomStep s head).1 rest := by
        simp only [renderRunGeoms]
      rw [hunfold] at hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · simp only [Prod.mk.injEq] at hhead
        obtain ⟨⟨hpre, hop⟩, heqr⟩ := hhead
        subst hpre; subst hop; subst heqr
        have hsub := renderGeomStep_admitted s head (renderGeomStep s head).1
          (renderGeomStep s head).2 hstep hchan
        have hgg : head.geom = g := by
          rw [hsub.1] at hr
          cases hr
          rfl
        have hprop := render_countsOnce s head.geom decl hdecl hsub.2
        exact ⟨hsub.2, hgg, hprop.1, hprop.2⟩
      · exact ih (renderGeomStep s head).1 pre op r htail hchan g decl hr
          hdecl

private def drawWitnessRegion : AccelRegion :=
  ⟨.global, ⟨0, 256⟩, false, false⟩

private def drawWitnessPipe : PipelineDecl :=
  { row := RenderRow.rdna
    geomFields := []
    fragFields := []
    fragFormats := []
    raster := ⟨.back, .ccw, 4⟩
    depth := ⟨.less, true, 1⟩
    targets := [⟨1, .opaque⟩]
    geomCost := some 100
    fragCost := some 50 }

private def drawWitnessState : RenderState :=
  { pipelines := [drawWitnessPipe], targetRegions := [drawWitnessRegion] }

private def drawWitnessOp : RenderDrawOp := ⟨0, 3, 7⟩

private def drawRefusedState : RenderState := {}

/-- An admitted draw runs: the witness draw submits and writes only held
    targets. -/
def RenderTargetsWrittenOnlyRunErfuellbarAussage : Prop :=
  ∃ (s : RenderState) (op : RenderDrawOp) (pre : RenderState)
    (r : RenderResult),
    (pre, op, r) ∈ renderRunDraws s [op] ∧ r.channel = none ∧
    ∃ pipe groups, r = .drawSubmitted pipe groups ∧
      targetsHeld pre pipe = true

theorem renderTargetsWrittenOnlyRun_erfuellbar :
    RenderTargetsWrittenOnlyRunErfuellbarAussage := by
  have hAdm : drawAdmissible drawWitnessState 0 3 = true := by decide
  obtain ⟨mid, hev⟩ : ∃ mid, evaluateDraw drawWitnessState 0 3 7 =
      some (mid, .drawSubmitted 0 3) :=
    ⟨_, by
      simp only [evaluateDraw, hAdm, reduceCtorEq, if_false]
      rfl⟩
  have hstep : renderDrawStep drawWitnessState drawWitnessOp =
      (mid, .drawSubmitted 0 3) := by
    simp only [renderDrawStep, drawWitnessOp, hev]
  have hrun : renderRunDraws drawWitnessState [drawWitnessOp] =
      [(drawWitnessState, drawWitnessOp, .drawSubmitted 0 3)] := by
    simp only [renderRunDraws, hstep]
  refine ⟨drawWitnessState, drawWitnessOp, drawWitnessState,
    .drawSubmitted 0 3, ?_, rfl, 0, 3, rfl, ?_⟩
  · rw [hrun]
    exact List.mem_cons.mpr (Or.inl rfl)
  · have hprop := render_targetsWrittenOnly drawWitnessState 0 3 7 mid _
      hev rfl
    exact hprop.1

/-- A draw without a pipeline is refused in the run. -/
def RenderTargetsWrittenOnlyRunRefusedAussage : Prop :=
  ∃ (s : RenderState) (op : RenderDrawOp) (pre : RenderState)
    (r : RenderResult),
    (pre, op, r) ∈ renderRunDraws s [op] ∧ r.channel ≠ none

theorem renderTargetsWrittenOnlyRun_refused :
    RenderTargetsWrittenOnlyRunRefusedAussage := by
  have hAdm : drawAdmissible drawRefusedState 0 3 = false := rfl
  obtain ⟨mid, hev⟩ : ∃ mid, evaluateDraw drawRefusedState 0 3 7 =
      some (mid, .elseRender 7) :=
    ⟨_, by
      simp only [evaluateDraw, hAdm, if_true]
      rfl⟩
  have hstep : renderDrawStep drawRefusedState drawWitnessOp =
      (mid, .elseRender 7) := by
    simp only [renderDrawStep, drawWitnessOp, hev]
  have hrun : renderRunDraws drawRefusedState [drawWitnessOp] =
      [(drawRefusedState, drawWitnessOp, .elseRender 7)] := by
    simp only [renderRunDraws, hstep]
  have hchan : (RenderResult.elseRender 7).channel ≠ none := by decide
  refine ⟨drawRefusedState, drawWitnessOp, drawRefusedState, .elseRender 7,
    ?_, hchan⟩
  · rw [hrun]
    exact List.mem_cons.mpr (Or.inl rfl)

private def geomWitnessBody : List RenderGuardedOp :=
  [⟨[], .meshCounts 1 1⟩, ⟨[], .meshVertex 0⟩]

private def geomWitnessDecl : GeometryDecl :=
  ⟨.grid 64 8, [⟨0, .clip⟩], 256, 256, geomWitnessBody, some 100⟩

private def geomWitnessState : RenderState :=
  { geometries := [geomWitnessDecl] }

private def geomWitnessOp : RenderGeomOp := ⟨0, 7⟩

private def geomRefusedState : RenderState := {}

/-- An admitted geometry runs: the witness declaration is admitted and
    every rasterizer index is in bounds. -/
def RenderIndexInBoundsRunErfuellbarAussage : Prop :=
  ∃ (s : RenderState) (op : RenderGeomOp) (pre : RenderState)
    (r : RenderResult),
    (pre, op, r) ∈ renderRunGeoms s [op] ∧ r.channel = none ∧
    ∃ g, r = .geometryOk g ∧
      ∀ i ∈ rasterReads pre op.geom, i < rasterEmitted pre op.geom

theorem renderIndexInBoundsRun_erfuellbar :
    RenderIndexInBoundsRunErfuellbarAussage := by
  have hAdm : geometryAdmissible geomWitnessState 0 = true := by decide
  obtain ⟨mid, hev⟩ : ∃ mid, evaluateGeometry geomWitnessState 0 7 =
      some (mid, .geometryOk 0) :=
    ⟨_, by
      simp only [evaluateGeometry, hAdm, reduceCtorEq, if_false]
      rfl⟩
  have hstep : renderGeomStep geomWitnessState geomWitnessOp =
      (mid, .geometryOk 0) := by
    simp only [renderGeomStep, geomWitnessOp, hev]
  have hrun : renderRunGeoms geomWitnessState [geomWitnessOp] =
      [(geomWitnessState, geomWitnessOp, .geometryOk 0)] := by
    simp only [renderRunGeoms, hstep]
  refine ⟨geomWitnessState, geomWitnessOp, geomWitnessState, .geometryOk 0,
    ?_, rfl, 0, rfl, ?_⟩
  · rw [hrun]
    exact List.mem_cons.mpr (Or.inl rfl)
  · exact render_indexInBounds geomWitnessState 0 hAdm

/-- A geometry without a declaration is refused in the run. -/
def RenderIndexInBoundsRunRefusedAussage : Prop :=
  ∃ (s : RenderState) (op : RenderGeomOp) (pre : RenderState)
    (r : RenderResult),
    (pre, op, r) ∈ renderRunGeoms s [op] ∧ r.channel ≠ none

theorem renderIndexInBoundsRun_refused :
    RenderIndexInBoundsRunRefusedAussage := by
  have hAdm : geometryAdmissible geomRefusedState 0 = false := rfl
  obtain ⟨mid, hev⟩ : ∃ mid, evaluateGeometry geomRefusedState 0 7 =
      some (mid, .elseRender 7) :=
    ⟨_, by
      simp only [evaluateGeometry, hAdm, if_true]
      rfl⟩
  have hstep : renderGeomStep geomRefusedState geomWitnessOp =
      (mid, .elseRender 7) := by
    simp only [renderGeomStep, geomWitnessOp, hev]
  have hrun : renderRunGeoms geomRefusedState [geomWitnessOp] =
      [(geomRefusedState, geomWitnessOp, .elseRender 7)] := by
    simp only [renderRunGeoms, hstep]
  have hchan : (RenderResult.elseRender 7).channel ≠ none := by decide
  refine ⟨geomRefusedState, geomWitnessOp, geomRefusedState, .elseRender 7,
    ?_, hchan⟩
  · rw [hrun]
    exact List.mem_cons.mpr (Or.inl rfl)


/-- An admitted geometry runs its counts once, uniformly. -/
def RenderCountsOnceRunErfuellbarAussage : Prop :=
  ∃ (s : RenderState) (op : RenderGeomOp) (pre : RenderState)
    (r : RenderResult) (decl : GeometryDecl),
    (pre, op, r) ∈ renderRunGeoms s [op] ∧ r.channel = none ∧
    pre.geometries[op.geom]? = some decl ∧
    bodyCountsCalls decl.body = 1 ∧ bodyCountsUniform decl.body = true

theorem renderCountsOnceRun_erfuellbar :
    RenderCountsOnceRunErfuellbarAussage := by
  have hAdm : geometryAdmissible geomWitnessState 0 = true := by decide
  have hGet : geomWitnessState.geometries[0]? = some geomWitnessDecl := rfl
  obtain ⟨mid, hev⟩ : ∃ mid, evaluateGeometry geomWitnessState 0 7 =
      some (mid, .geometryOk 0) :=
    ⟨_, by
      simp only [evaluateGeometry, hAdm, reduceCtorEq, if_false]
      rfl⟩
  have hstep : renderGeomStep geomWitnessState geomWitnessOp =
      (mid, .geometryOk 0) := by
    simp only [renderGeomStep, geomWitnessOp, hev]
  have hrun : renderRunGeoms geomWitnessState [geomWitnessOp] =
      [(geomWitnessState, geomWitnessOp, .geometryOk 0)] := by
    simp only [renderRunGeoms, hstep]
  refine ⟨geomWitnessState, geomWitnessOp, geomWitnessState, .geometryOk 0,
    geomWitnessDecl, ?_, rfl, hGet, ?_, ?_⟩
  · rw [hrun]
    exact List.mem_cons.mpr (Or.inl rfl)
  · have hprop := render_countsOnce geomWitnessState 0 geomWitnessDecl hGet
      hAdm
    exact hprop.1
  · have hprop := render_countsOnce geomWitnessState 0 geomWitnessDecl hGet
      hAdm
    exact hprop.2

/-- The same refused declaration has no counts fact in its run. -/
def RenderCountsOnceRunRefusedAussage : Prop :=
  ∃ (s : RenderState) (op : RenderGeomOp) (pre : RenderState)
    (r : RenderResult),
    (pre, op, r) ∈ renderRunGeoms s [op] ∧ r.channel ≠ none

theorem renderCountsOnceRun_refused : RenderCountsOnceRunRefusedAussage := by
  have hAdm : geometryAdmissible geomRefusedState 0 = false := rfl
  obtain ⟨mid, hev⟩ : ∃ mid, evaluateGeometry geomRefusedState 0 7 =
      some (mid, .elseRender 7) :=
    ⟨_, by
      simp only [evaluateGeometry, hAdm, if_true]
      rfl⟩
  have hstep : renderGeomStep geomRefusedState geomWitnessOp =
      (mid, .elseRender 7) := by
    simp only [renderGeomStep, geomWitnessOp, hev]
  have hrun : renderRunGeoms geomRefusedState [geomWitnessOp] =
      [(geomRefusedState, geomWitnessOp, .elseRender 7)] := by
    simp only [renderRunGeoms, hstep]
  have hchan : (RenderResult.elseRender 7).channel ≠ none := by decide
  refine ⟨geomRefusedState, geomWitnessOp, geomRefusedState, .elseRender 7,
    ?_, hchan⟩
  · rw [hrun]
    exact List.mem_cons.mpr (Or.inl rfl)

end Gabbro.Core.Ast.LowLevel.AccelRender
