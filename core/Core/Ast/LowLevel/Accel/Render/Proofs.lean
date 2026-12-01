module

public import Core.Ast.LowLevel.Accel.Render.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRender

open Gabbro.Core.Text
open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel

theorem render_print : RenderPrintAussage := by
  intro form tree
  exact render_production_print tree

theorem render_elaborate : RenderElaborateAussage := by
  intro form tree scope op helab
  cases tree with
  | geometryMeshGrid name _ _ _ _ _ _ _ elseHandler =>
      cases hg : scope.geometry name with
      | none =>
          simp only [elaborateRender, hg] at helab
          cases helab
      | some g =>
          cases hh : scope.handler elseHandler with
          | none =>
              simp only [elaborateRender, hg, hh] at helab
              cases helab
          | some h =>
              simp only [elaborateRender, hg, hh] at helab
              cases helab
              exact ⟨g, h, hg, hh, rfl⟩
  | geometryMeshIndexed name _ _ _ _ _ _ _ _ elseHandler =>
      cases hg : scope.geometry name with
      | none =>
          simp only [elaborateRender, hg] at helab
          cases helab
      | some g =>
          cases hh : scope.handler elseHandler with
          | none =>
              simp only [elaborateRender, hg, hh] at helab
              cases helab
          | some h =>
              simp only [elaborateRender, hg, hh] at helab
              cases helab
              exact ⟨g, h, hg, hh, rfl⟩
  | geometryLaunchGrid name _ _ _ _ _ _ elseHandler =>
      cases hg : scope.geometry name with
      | none =>
          simp only [elaborateRender, hg] at helab
          cases helab
      | some g =>
          cases hh : scope.handler elseHandler with
          | none =>
              simp only [elaborateRender, hg, hh] at helab
              cases helab
          | some h =>
              simp only [elaborateRender, hg, hh] at helab
              cases helab
              exact ⟨g, h, hg, hh, rfl⟩
  | geometryLaunchIndexed name _ _ _ _ _ _ _ elseHandler =>
      cases hg : scope.geometry name with
      | none =>
          simp only [elaborateRender, hg] at helab
          cases helab
      | some g =>
          cases hh : scope.handler elseHandler with
          | none =>
              simp only [elaborateRender, hg, hh] at helab
              cases helab
          | some h =>
              simp only [elaborateRender, hg, hh] at helab
              cases helab
              exact ⟨g, h, hg, hh, rfl⟩
  | fragment name _ _ _ _ elseHandler =>
      cases hf : scope.fragment name with
      | none =>
          simp only [elaborateRender, hf] at helab
          cases helab
      | some f =>
          cases hh : scope.handler elseHandler with
          | none =>
              simp only [elaborateRender, hf, hh] at helab
              cases helab
          | some h =>
              simp only [elaborateRender, hf, hh] at helab
              cases helab
              exact ⟨f, h, hf, hh, rfl⟩
  | pipeline name family geom frag cull front samples test dw df cf blend elseHandler =>
      cases hg : scope.geometry geom with
      | none =>
          simp only [elaborateRender, hg] at helab
          cases helab
      | some g =>
          cases hf : scope.fragment frag with
          | none =>
              simp only [elaborateRender, hg, hf] at helab
              cases helab
          | some f =>
              cases hh : scope.handler elseHandler with
              | none =>
                  simp only [elaborateRender, hg, hf, hh] at helab
                  cases helab
              | some h =>
                  cases hp : scope.pipeline name with
                  | none =>
                      simp only [elaborateRender, hg, hf, hh, hp] at helab
                      cases helab
                  | some _ =>
                      simp only [elaborateRender, hg, hf, hh, hp] at helab
                      cases helab
                      exact ⟨g, f, h, hg, hf, hh, rfl⟩
  | draw pipe groups _ _ elseHandler =>
      cases hp : scope.pipeline pipe with
      | none =>
          simp only [elaborateRender, hp] at helab
          cases helab
      | some p =>
          cases hh : scope.handler elseHandler with
          | none =>
              simp only [elaborateRender, hp, hh] at helab
              cases helab
          | some h =>
              simp only [elaborateRender, hp, hh] at helab
              cases helab
              exact ⟨p, h, hp, hh, rfl⟩

theorem render_else : RenderElseAussage := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s geom handler h
    simp only [evaluateGeometry, h, if_true]
  · intro s frag handler h
    simp only [evaluateFragment, h, if_true]
  · intro s family geom frag cull front samples test dw df cf blend handler h
    simp only [evaluatePipeline, h, if_true]
  · intro s pipe groups handler h
    simp only [evaluateDraw, h, if_true]

theorem render_noHalt : RenderNoHaltAussage := by
  intro op s next r _
  cases r <;> rfl

theorem render_targetsWrittenOnly : RenderTargetsWrittenOnlyAussage := by
  intro s pipe groups handler next r heval hRes
  simp only [evaluateDraw] at heval
  cases hAdm : drawAdmissible s pipe groups with
  | false =>
      simp only [hAdm, if_true] at heval
      cases heval
      simp only [RenderResult.drawSubmitted, RenderResult.elseRender,
        reduceCtorEq] at hRes
  | true =>
      have hCond : (drawAdmissible s pipe groups = false) = False := by
        simp only [hAdm, reduceCtorEq]
      simp only [hCond, if_false] at heval
      cases heval
      simp only at hRes
      have hHeld : targetsHeld s pipe = true := by
        simp only [drawAdmissible, hAdm] at hAdm
        cases hPipe : s.pipelines[pipe]? with
        | none =>
            simp only [hPipe] at hAdm
            cases hAdm
        | some _ =>
            simp only [hPipe] at hAdm
            simp only [Bool.and_eq_true] at hAdm
            exact hAdm.1
      refine ⟨hHeld, ?_⟩
      intro region hMem
      simp only [drawWrittenRegions] at hMem
      cases hPipe : s.pipelines[pipe]? with
      | none =>
          simp only [hPipe] at hMem
          cases hMem
      | some p =>
          simp only [hPipe] at hMem
          have hLen : p.targets.length ≤ s.targetRegions.length := by
            simp only [targetsHeld, hPipe, decide_eq_true_eq] at hHeld
            exact hHeld
          have hLt : region < p.targets.length := by
            simp only [List.mem_range] at hMem
            exact hMem
          omega

theorem render_indexInBounds : RenderIndexInBoundsAussage := by
  intro s geom hAdm i hMem
  cases hGet : s.geometries[geom]? with
  | none =>
      simp only [geometryAdmissible, hGet] at hAdm
      cases hAdm
  | some decl =>
      have hMem' : i ∈ bodyIndices decl.body := by
        simp only [rasterReads, hGet] at hMem
        exact hMem
      have hEmit : rasterEmitted s geom = bodyEmitV decl.body := by
        simp only [rasterEmitted, hGet]
      rw [hEmit]
      have hIndices : indicesInRange decl = true := by
        simp only [geometryAdmissible, hGet] at hAdm
        cases h1 : countsUnderMax decl with
        | false =>
            simp only [h1, Bool.false_and] at hAdm
            cases hAdm
        | true =>
            simp only [h1, Bool.true_and] at hAdm
            cases h2 : indicesInRange decl with
            | false =>
                simp only [h2, Bool.false_and] at hAdm
                cases hAdm
            | true =>
                rfl
      exact (indicesInRange_iff decl).1 hIndices i hMem'

theorem render_countsOnce : RenderCountsOnceAussage := by
  intro s geom decl hGet hAdm
  simp only [geometryAdmissible, hGet] at hAdm
  have hOnce : countsOnceUniform decl = true := by
    cases h1 : countsUnderMax decl with
    | false =>
        simp only [h1, Bool.false_and] at hAdm
        cases hAdm
    | true =>
        simp only [h1, Bool.true_and] at hAdm
        cases h2 : indicesInRange decl with
        | false =>
            simp only [h2, Bool.false_and] at hAdm
            cases hAdm
        | true =>
            simp only [h2, Bool.true_and] at hAdm
            cases h3 : countsOnceUniform decl with
            | false =>
                simp only [h3, Bool.false_and] at hAdm
                cases hAdm
            | true =>
                rfl
  exact (countsOnceUniform_iff decl).1 hOnce

theorem render_completion : RenderCompletionAussage := by
  intro s pipe handler next p g heval
  simp only [evaluateDrawCompletion] at heval
  cases hfind : s.dispatch.submitted.find? (fun e => e.device == pipe) with
  | none =>
      simp only [hfind] at heval
      cases heval
  | some found =>
      simp only [hfind] at heval
      by_cases hready : s.dispatch.completionAnswer = true ∧ s.dispatch.fenceValue ≥ found.fence
      · simp only [if_pos hready] at heval
        cases heval
        have hmem : found ∈ s.dispatch.submitted :=
          List.mem_of_find?_eq_some hfind
        have hpred := List.find?_some (p := fun e : AccelDispatch.DispatchEntry => e.device == pipe) hfind
        have hfst : found.device = pipe := beq_iff_eq.mp hpred
        refine ⟨found, hmem, rfl, ?_, rfl, ?_, ?_⟩
        · simp only [hfst]
        · exact hready.2
        · simp only [List.mem_cons]
          exact Or.inl True.intro
      · simp only [hready] at heval
        by_cases hb : s.dispatch.budget = 0
        · simp only [hb] at heval
          cases heval
        · simp only [hb] at heval
          cases heval

theorem render_budget : RenderBudgetAussage := by
  intro s pipe handler next hbudget hsome hanswer heval
  simp only [evaluateDrawCompletion] at heval
  cases hfind : s.dispatch.submitted.find? (fun e => e.device == pipe) with
  | none =>
      simp only [hfind] at heval
      cases heval
      exact rfl
  | some entry =>
      simp only [hfind] at heval
      have hready : ¬ (s.dispatch.completionAnswer = true ∧ s.dispatch.fenceValue ≥ entry.fence) := by
        intro h
        rw [h.1] at hanswer
        cases hanswer
      simp only [if_neg hready, if_pos hbudget] at heval
      cases heval
      exact rfl

private def witnessFields : List VertexField :=
  [⟨0, .clip⟩, ⟨1, .smooth⟩]

private def witnessGeomBody : List RenderGuardedOp :=
  [⟨[], .meshCounts 2 1⟩, ⟨[], .meshVertex 0⟩, ⟨[], .meshVertex 1⟩,
    ⟨[], .meshPrimitive 0⟩, ⟨[], .meshPrimitive 1⟩]

private def witnessFragBody : List RenderGuardedOp :=
  [⟨[], .deriv 0⟩]

private def witnessGeomMesh : GeometryDecl :=
  ⟨.grid 64 8, witnessFields, 256, 256, witnessGeomBody, some 100⟩

private def witnessGeomIndexed : GeometryDecl :=
  ⟨.indexed 0 1 8, witnessFields, 256, 128, witnessGeomBody, some 100⟩

private def witnessFrag : FragmentDecl :=
  ⟨witnessFields, [1], witnessFragBody, some 50⟩

private def witnessRegion : AccelRegion :=
  ⟨.global, ⟨0, 256⟩, false, false⟩

private def witnessState : RenderState :=
  { dispatch := {}, geometries := [witnessGeomMesh, witnessGeomIndexed],
    fragments := [witnessFrag], targetRegions := [witnessRegion] }

theorem render_satisfiable : RenderSatisfiableAussage := by
  let s := witnessState
  let mid : RenderState :=
    { advanceDispatch s with pipelines := s.pipelines ++
      [⟨RenderRow.rdna, witnessFields, witnessFields, [1], ⟨.back, .ccw, 4⟩,
        ⟨.less, true, 1⟩, [⟨1, .alpha⟩], some 100, some 50⟩] }
  let next : RenderState :=
    { advanceDispatch mid with dispatch :=
      { (advanceDispatch mid).dispatch with submitted :=
        [⟨0, ⟨0, mid.dispatch.layout⟩, ⟨0, mid.dispatch.layout⟩, 3⟩] } }
  let sNext : RenderState :=
    { next with dispatch :=
      { next.dispatch with fenceValue := 3, completionAnswer := true, budget := 1 } }
  let done : RenderState :=
    { advanceDispatch sNext with dispatch :=
      { (advanceDispatch sNext).dispatch with submitted := [], completed :=
        [⟨0, ⟨0, next.dispatch.layout⟩, ⟨0, next.dispatch.layout⟩, 3⟩] } }
  refine ⟨s, mid, next, done, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem render_mismatch_refused : RenderMismatchRefusedAussage := by
  refine ⟨[⟨0, .clip⟩], [⟨0, .smooth⟩], ?_, rfl⟩
  · intro h
    have hhead := (List.cons.inj h).1
    simp only [VertexField.mk.injEq] at hhead
    cases hhead.2

theorem render_counts_refused : RenderCountsRefusedAussage := by
  let decl : GeometryDecl :=
    ⟨.grid 8 8, witnessFields, 1, 256,
      [⟨[], .meshVertex 0⟩, ⟨[], .meshVertex 1⟩], some 10⟩
  have hV : bodyEmitV decl.body = 2 := rfl
  have hMaxV : decl.maxV = 1 := rfl
  refine ⟨decl, Or.inl (by omega), rfl⟩

theorem render_index_refused : RenderIndexRefusedAussage := by
  let decl : GeometryDecl :=
    ⟨.grid 8 8, witnessFields, 256, 128,
      [⟨[], .meshVertex 0⟩, ⟨[], .meshPrimitive 5⟩], some 10⟩
  have hV : bodyEmitV decl.body = 1 := rfl
  have hIdx : bodyIndices decl.body = [5] := rfl
  refine ⟨decl, ⟨5, by simp only [hIdx]; exact List.mem_singleton.mpr rfl, by omega⟩,
    rfl⟩

theorem render_countsOnce_refused : RenderCountsOnceRefusedAussage := by
  let decl : GeometryDecl :=
    ⟨.grid 8 8, witnessFields, 256, 256,
      [⟨[], .meshCounts 1 1⟩, ⟨[], .meshCounts 1 1⟩], some 10⟩
  have hCalls : bodyCountsCalls decl.body = 2 := rfl
  refine ⟨decl, Or.inl (by omega), rfl⟩

theorem render_deriv_refused : RenderDerivRefusedAussage := by
  let frag : FragmentDecl :=
    ⟨witnessFields, [1], [⟨[.laneLess 4], .deriv 0⟩], some 50⟩
  exact ⟨frag, rfl, rfl⟩

theorem render_targets_refused : RenderTargetsRefusedAussage := by
  refine ⟨⟨witnessFields, [9], witnessFragBody, some 50⟩, [⟨1, .opaque⟩],
    ⟨9, List.mem_singleton.mpr rfl, by
      intro h
      have hMap : ([⟨1, BlendMode.opaque⟩] : List TargetParam).map TargetParam.format =
        [1] := rfl
      simp only [hMap, List.mem_singleton] at h
      omega⟩,
    rfl⟩

theorem render_cost_refused : RenderCostRefusedAussage := by
  refine ⟨witnessGeomBody, [], some 1, some 50, Or.inl rfl, rfl⟩

theorem render_vendor_refused : RenderVendorRefusedAussage := by
  intro h
  simp only [rowOfFamily, RenderRow.gut, RenderRow.vendor,
    RenderFamily.documented] at h
  rcases h with ⟨hdoc, _⟩
  cases hdoc

end Gabbro.Core.Ast.LowLevel.AccelRender
