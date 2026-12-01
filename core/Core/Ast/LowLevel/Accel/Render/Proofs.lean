module

public import Core.Ast.LowLevel.Accel.Render.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRender

open Gabbro.Core.Text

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
  | geometryLaunchIndexed name _ _ _ _ _ _ _ _ elseHandler =>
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
  | draw pipeline groups _ _ elseHandler =>
      cases hp : scope.pipeline pipeline with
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
  intro op s next r heval
  cases op with
  | declareGeometry geom handler =>
      simp only [RenderInstruction.evaluate, evaluateGeometry] at heval
      cases h : geometryAdmissible s geom with
      | false =>
          simp only [h, if_true] at heval
          cases heval
          rfl
      | true =>
          simp only [h, Bool.true_eq_false, if_false] at heval
          cases heval
          rfl
  | declareFragment frag handler =>
      simp only [RenderInstruction.evaluate, evaluateFragment] at heval
      cases h : fragmentAdmissible s frag with
      | false =>
          simp only [h, if_true] at heval
          cases heval
          rfl
      | true =>
          simp only [h, Bool.true_eq_false, if_false] at heval
          cases heval
          rfl
  | installPipeline family geom frag cull front samples test dw df cf blend handler =>
      simp only [RenderInstruction.evaluate, evaluatePipeline] at heval
      cases h : pipelineAdmissible s family geom frag samples df cf with
      | false =>
          simp only [h, if_true] at heval
          cases heval
          rfl
      | true =>
          simp only [h, Bool.true_eq_false, if_false] at heval
          cases hm : s.geometries[geom]? with
          | none =>
              simp only [hm] at heval
              cases hf : s.fragments[frag]? with
              | none =>
                  simp only [hf] at heval
                  cases heval
                  rfl
              | some _ =>
                  simp only [hf] at heval
                  cases heval
                  rfl
          | some _ =>
              simp only [hm] at heval
              cases hf : s.fragments[frag]? with
              | none =>
                  simp only [hf] at heval
                  cases heval
                  rfl
              | some _ =>
                  simp only [hf] at heval
                  cases heval
                  rfl
  | submitDraw pipe groups handler =>
      simp only [RenderInstruction.evaluate, evaluateDraw] at heval
      cases h : drawAdmissible s pipe groups with
      | false =>
          simp only [h, if_true] at heval
          cases heval
          rfl
      | true =>
          simp only [h, Bool.true_eq_false, if_false] at heval
          cases heval
          rfl
  | completeDraw pipe handler =>
      simp only [RenderInstruction.evaluate, evaluateDrawCompletion] at heval
      cases hfind : s.submitted.find? (fun e => e.1 == pipe) with
      | none =>
          simp only [hfind] at heval
          cases heval
          rfl
      | some entry =>
          simp only [hfind] at heval
          by_cases hready : s.completionAnswer = true ∧ s.fenceValue ≥ entry.2
          · simp only [hready, if_true] at heval
            cases heval
            rfl
          · by_cases hb : s.budget = 0
            · simp only [hready, hb, if_false, if_true] at heval
              cases heval
              rfl
            · simp only [hready, hb, if_false] at heval
              cases heval
              rfl

theorem render_completion : RenderCompletionAussage := by
  intro s pipe handler next p g heval
  simp only [evaluateDrawCompletion] at heval
  cases hfind : s.submitted.find? (fun e => e.1 == pipe) with
  | none =>
      simp only [hfind] at heval
      cases heval
  | some found =>
      simp only [hfind] at heval
      by_cases hready : s.completionAnswer = true ∧ s.fenceValue ≥ found.2
      · simp only [hready, if_true] at heval
        cases heval
        exact ⟨List.mem_of_find?_eq_some hfind, Or.inl rfl⟩
      · by_cases hb : s.budget = 0
        · simp only [hready, hb, if_false, if_true] at heval
          cases heval
        · simp only [hready, hb, if_false] at heval
          cases heval

theorem render_budget : RenderBudgetAussage := by
  intro s pipe handler next hbudget hsome hanswer heval
  simp only [evaluateDrawCompletion] at heval
  cases hfind : s.submitted.find? (fun e => e.1 == pipe) with
  | none =>
      simp only [hfind] at heval
      cases heval
      exact rfl
  | some entry =>
      simp only [hfind] at heval
      have hready : ¬ (s.completionAnswer = true ∧ s.fenceValue ≥ entry.2) := by
        intro h
        exact hanswer h.1
      simp only [hready, hbudget, if_false, if_true] at heval
      cases heval
      rfl

private def witnessFields : List VertexField :=
  [⟨0, .clip⟩, ⟨1, .smooth⟩]

private def witnessGeomMesh : GeometryDecl :=
  ⟨.grid 64 8, witnessFields, 256, 256, 64, 32, [0, 1, 2], 1, true, some 100⟩

private def witnessGeomIndexed : GeometryDecl :=
  ⟨.indexed 0 1 8, witnessFields, 256, 128, 32, 16, [0, 1], 1, true, some 100⟩

private def witnessFrag : FragmentDecl :=
  ⟨witnessFields, [1], true, some 50⟩

private def witnessState : RenderMachineState :=
  { geometries := [witnessGeomMesh, witnessGeomIndexed],
    fragments := [witnessFrag] }

theorem render_satisfiable : RenderSatisfiableAussage := by
  let s := witnessState
  have hgeom0 : geometryAdmissible s 0 = true := by decide
  have hgeom1 : geometryAdmissible s 1 = true := by decide
  have hfrag : fragmentAdmissible s 0 = true := by decide
  have hpipe : pipelineAdmissible s .rdna 0 0 4 1 1 = true := by decide
  have hevalPipe : evaluatePipeline s .rdna 0 0 .back .ccw 4 .less 1 1 1 .alpha 7 =
      some ({ s with pc := s.pc + 1,
        pipelines := s.pipelines ++
          [⟨RenderRow.rdna, witnessFields, witnessFields, ⟨.back, .ccw, 4⟩,
            ⟨.less, true, 1⟩, [⟨1, .alpha⟩], some 100, some 50⟩] },
        .pipelineOk 0) := by
    simp only [evaluatePipeline, hpipe, Bool.true_eq_false, if_false,
      witnessState, s, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, Option.some.injEq, reduceCtorEq, and_self]
  let mid : RenderMachineState :=
    { s with pc := s.pc + 1,
      pipelines := s.pipelines ++
        [⟨RenderRow.rdna, witnessFields, witnessFields, ⟨.back, .ccw, 4⟩,
          ⟨.less, true, 1⟩, [⟨1, .alpha⟩], some 100, some 50⟩] }
  have hmidPipe : mid.pipelines.length = 1 := by
    simp only [mid, s, witnessState]
  have hdraw : drawAdmissible mid 0 3 = true := by
    simp only [drawAdmissible, mid, s, witnessState, List.getElem?_cons_zero,
      decide_eq_true_eq]
  have hevalDraw : evaluateDraw mid 0 3 7 =
      some ({ mid with pc := mid.pc + 1, submitted := [(0, 3)] },
        .drawSubmitted 0 3) := by
    simp only [evaluateDraw, hdraw, Bool.true_eq_false, if_false, mid, s,
      witnessState, List.getElem?_cons_zero]
  let next : RenderMachineState :=
    { mid with pc := mid.pc + 1, submitted := [(0, 3)] }
  have hcomplete : evaluateDrawCompletion
      { next with fenceValue := 3, completionAnswer := true, budget := 1 } 0 7 =
      some ({ next with fenceValue := 3, completionAnswer := true, budget := 1,
        pc := next.pc + 1, submitted := [], completed := [(0, 3)] },
        .drawCompleted 0 3) := by
    simp only [evaluateDrawCompletion, next, mid, s, witnessState,
      List.find?_cons, beq_self_eq_true, decide_eq_true_eq, reduceCtorEq,
      and_true, if_true, List.filter_cons, bne_self_eq_false,
      Bool.false_eq_true, if_false, List.filter_nil]
  refine ⟨s, next, mid,
    { next with fenceValue := 3, completionAnswer := true, budget := 1 },
    rfl, rfl, hgeom0, hgeom1, hfrag, hpipe, ?_, hdraw, ?_, ?_⟩
  · simp only [hevalPipe, mid, hmidPipe, Nat.reduceAdd]
  · simp only [hevalDraw, next]
  · simp only [hcomplete, next]

theorem render_mismatch_refused : RenderMismatchRefusedAussage := by
  refine ⟨[⟨0, .clip⟩], [⟨0, .smooth⟩], by decide, by decide⟩

theorem render_counts_refused : RenderCountsRefusedAussage := by
  let decl : GeometryDecl :=
    ⟨.grid 8 8, witnessFields, 4, 256, 8, 2, [0, 1], 1, true, some 10⟩
  exact ⟨decl, by decide, by decide⟩

theorem render_index_refused : RenderIndexRefusedAussage := by
  let decl : GeometryDecl :=
    ⟨.grid 8 8, witnessFields, 256, 256, 2, 1, [0, 5], 1, true, some 10⟩
  exact ⟨decl, by decide, by decide⟩

theorem render_countsOnce_refused : RenderCountsOnceRefusedAussage := by
  let decl : GeometryDecl :=
    ⟨.grid 8 8, witnessFields, 256, 256, 8, 2, [0], 2, true, some 10⟩
  exact ⟨decl, by decide, by decide⟩

theorem render_deriv_refused : RenderDerivRefusedAussage := by
  refine ⟨⟨witnessFields, [1], false, some 50⟩, rfl, rfl⟩

theorem render_targets_refused : RenderTargetsRefusedAussage := by
  exact ⟨⟨witnessFields, [9], true, some 50⟩, [⟨1, .opaque⟩],
    by decide, by decide⟩

theorem render_cost_refused : RenderCostRefusedAussage := by
  exact ⟨none, some 50, by decide, by decide⟩

theorem render_vendor_refused : RenderVendorRefusedAussage := by
  intro h
  simp only [rowOfFamily, RenderRow.gut, RenderRow.vendor,
    RenderFamily.documented] at h
  rcases h with ⟨hdoc, _⟩
  cases hdoc

end Gabbro.Core.Ast.LowLevel.AccelRender
