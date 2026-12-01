module

public import Core.Ast.LowLevel.Accel.PerfCells.Traces

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.PerfCells

open Gabbro.Core.Ast.LowLevel.Accel Katalog
open Gabbro.Core.Ast.LowLevel.AccelDispatch

/-- A grid barrier of a resident cooperative dispatch advances with a step. -/
theorem evaluateGridBarrier_stepped (dispatch : AccelDispatchState)
    (s : PerfState) (handler : Nat)
    (hcoop : dispatch.cooperative = true)
    (hres : s.groupCount ≤ dispatch.residentGroups) :
    ∃ next, evaluateGridBarrier dispatch s handler = some (next, .stepped) := by
  have hadm : gridBarrierAdmissible dispatch s.groupCount = true :=
    (gridBarrierAdmissible_iff dispatch s.groupCount).2 ⟨hcoop, hres⟩
  rw [evaluateGridBarrier, if_pos hadm]
  exact ⟨_, rfl⟩

theorem perfRun_readFree_aux : ∀ (dispatch : AccelDispatchState)
    (s : PerfState) (body : PerfBody) (uniform : Bool),
    ∀ step ∈ (perfExecBody dispatch s body uniform).2,
      step.result.channel = none →
      ∀ buf ∈ perfOpReads step.op, step.pre.pending.contains buf = false := by
  intro dispatch s body uniform
  induction dispatch, s, body, uniform using perfExecBody_rect with
  | case1 dispatch s uniform =>
      intro step hmem hchan buf hbuf
      rw [perfExecBody_nil2] at hmem
      exact (List.not_mem_nil hmem).elim
  | case2 dispatch s instr rest uniform ih =>
      intro step hmem hchan buf hbuf
      rw [perfExecBody_op2] at hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact perfExecOp_readFree dispatch s instr uniform _ _ rfl hchan buf
          hbuf
      · exact ih _ hmem hchan buf hbuf
  | case3 dispatch s cond thenB elseB rest uniform hcond ih_then ih_rest =>
      intro step hmem hchan buf hbuf
      rw [perfExecBody_branchTrue _ _ _ _ _ _ _ hcond] at hmem
      simp only [List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact ih_then _ hmem hchan buf hbuf
      · exact ih_rest _ hmem hchan buf hbuf
  | case4 dispatch s cond thenB elseB rest uniform hcond ih_else ih_rest =>
      intro step hmem hchan buf hbuf
      rw [perfExecBody_branchFalse _ _ _ _ _ _ _ hcond] at hmem
      simp only [List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact ih_else _ hmem hchan buf hbuf
      · exact ih_rest _ hmem hchan buf hbuf

theorem perfRun_readFree : PerfReadAfterWaitAussage := by
  intro dispatch s body final trace hexec step hmem hchan buf hbuf
  have htr : trace = (perfExecBody dispatch s body true).2 :=
    (congrArg Prod.snd hexec).symm
  rw [htr] at hmem
  exact perfRun_readFree_aux dispatch s body true step hmem hchan buf hbuf

theorem perfRun_convergent_aux : ∀ (dispatch : AccelDispatchState)
    (s : PerfState) (body : PerfBody) (uniform : Bool),
    perfStmtsConvergent body uniform = true →
    ∀ step ∈ (perfExecBody dispatch s body uniform).2,
      perfOpNeedsConvergence step.op = true → step.uniform = true := by
  intro dispatch s body uniform
  induction dispatch, s, body, uniform using perfExecBody_rect with
  | case1 dispatch s uniform =>
      intro hconv step hmem hneed
      rw [perfExecBody_nil2] at hmem
      exact (List.not_mem_nil hmem).elim
  | case2 dispatch s instr rest uniform ih =>
      intro hconv step hmem hneed
      have hunfold : perfStmtsConvergent (.op instr :: rest) uniform =
          (((!perfOpNeedsConvergence instr) || uniform) &&
            perfStmtsConvergent rest uniform) := by
            simp only [perfStmtsConvergent]
      rw [perfExecBody_op2] at hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · have hneed' : perfOpNeedsConvergence instr = true := hneed
        rw [hunfold, hneed', Bool.not_true, Bool.false_or] at hconv
        exact band_true_left _ _ hconv
      · have hrest : perfStmtsConvergent rest uniform = true := by
          rw [hunfold] at hconv
          exact band_true_right _ _ hconv
        exact ih hrest _ hmem hneed
  | case3 dispatch s cond thenB elseB rest uniform hcond ih_then ih_rest =>
      intro hconv step hmem hneed
      have hunfold : perfStmtsConvergent
          (.branch cond thenB elseB :: rest) uniform =
          (perfStmtsConvergent thenB (uniform && cond.uniform) &&
            perfStmtsConvergent elseB (uniform && cond.uniform) &&
            perfStmtsConvergent rest uniform) := by
            simp only [perfStmtsConvergent]
      rw [hunfold] at hconv
      have hthen : perfStmtsConvergent thenB (uniform && cond.uniform) = true :=
        band_true_left _ _ (band_true_left _ _ hconv)
      have hrest : perfStmtsConvergent rest uniform = true :=
        band_true_right _ _ hconv
      rw [perfExecBody_branchTrue _ _ _ _ _ _ _ hcond] at hmem
      simp only [List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact ih_then hthen _ hmem hneed
      · exact ih_rest hrest _ hmem hneed
  | case4 dispatch s cond thenB elseB rest uniform hcond ih_else ih_rest =>
      intro hconv step hmem hneed
      have hunfold : perfStmtsConvergent
          (.branch cond thenB elseB :: rest) uniform =
          (perfStmtsConvergent thenB (uniform && cond.uniform) &&
            perfStmtsConvergent elseB (uniform && cond.uniform) &&
            perfStmtsConvergent rest uniform) := by
            simp only [perfStmtsConvergent]
      rw [hunfold] at hconv
      have helse : perfStmtsConvergent elseB (uniform && cond.uniform) = true :=
        band_true_right _ _ (band_true_left _ _ hconv)
      have hrest : perfStmtsConvergent rest uniform = true :=
        band_true_right _ _ hconv
      rw [perfExecBody_branchFalse _ _ _ _ _ _ _ hcond] at hmem
      simp only [List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact ih_else helse _ hmem hneed
      · exact ih_rest hrest _ hmem hneed

theorem perfRun_subgroupConvergent : PerfSubgroupConvergentAussage := by
  intro dispatch s body final trace hexec hconv step hmem hneed
  have htr : trace = (perfExecBody dispatch s body true).2 :=
    (congrArg Prod.snd hexec).symm
  rw [htr] at hmem
  exact perfRun_convergent_aux dispatch s body true hconv step hmem hneed

theorem perfRun_grid_aux : ∀ (dispatch : AccelDispatchState)
    (s : PerfState) (body : PerfBody) (uniform : Bool),
    dispatch.cooperative = true → s.groupCount ≤ dispatch.residentGroups →
    ∀ step ∈ (perfExecBody dispatch s body uniform).2,
      (∃ handler, step.op = .gridBarrier handler) → step.result = .stepped := by
  intro dispatch s body uniform
  induction dispatch, s, body, uniform using perfExecBody_rect with
  | case1 dispatch s uniform =>
      intro hcoop hres step hmem hop
      rw [perfExecBody_nil2] at hmem
      exact (List.not_mem_nil hmem).elim
  | case2 dispatch s instr rest uniform ih =>
      intro hcoop hres step hmem hop
      rw [perfExecBody_op2] at hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · obtain ⟨handler, hop⟩ := hop
        have hinstr : instr = .gridBarrier handler := hop
        subst hinstr
        obtain ⟨next', hsome⟩ :=
          evaluateGridBarrier_stepped dispatch s handler hcoop hres
        have heval : perfExecOp dispatch s (.gridBarrier handler) uniform =
            (next', .stepped) := by
          simp only [perfExecOp, hsome, forceElse_some]
        rw [heval]
      · have hnext := perfExecOp_groupCount dispatch s instr uniform
        have hres' : (perfExecOp dispatch s instr uniform).1.groupCount ≤
            dispatch.residentGroups := by
          rw [hnext]
          exact hres
        exact ih hcoop hres' _ hmem hop
  | case3 dispatch s cond thenB elseB rest uniform hcond ih_then ih_rest =>
      intro hcoop hres step hmem hop
      rw [perfExecBody_branchTrue _ _ _ _ _ _ _ hcond] at hmem
      simp only [List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact ih_then hcoop hres _ hmem hop
      · have hmid := perfExecBody_final_groupCount_aux dispatch s thenB
          (uniform && cond.uniform)
        have hres' : (perfExecBody dispatch s thenB
            (uniform && cond.uniform)).1.groupCount ≤
            dispatch.residentGroups := by
          rw [hmid]
          exact hres
        exact ih_rest hcoop hres' _ hmem hop
  | case4 dispatch s cond thenB elseB rest uniform hcond ih_else ih_rest =>
      intro hcoop hres step hmem hop
      rw [perfExecBody_branchFalse _ _ _ _ _ _ _ hcond] at hmem
      simp only [List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact ih_else hcoop hres _ hmem hop
      · have hmid := perfExecBody_final_groupCount_aux dispatch s elseB
          (uniform && cond.uniform)
        have hres' : (perfExecBody dispatch s elseB
            (uniform && cond.uniform)).1.groupCount ≤
            dispatch.residentGroups := by
          rw [hmid]
          exact hres
        exact ih_rest hcoop hres' _ hmem hop
theorem perfRun_reduce_aux : ∀ (dispatch : AccelDispatchState)
    (s : PerfState) (body : PerfBody) (uniform : Bool),
    ∀ step ∈ (perfExecBody dispatch s body uniform).2,
    ∀ (rop : PerfReduceOp) (x pred lane out handler : Nat),
      step.op = .subgroup (.reduce rop) x pred lane out handler →
      step.uniform = true → step.pre.group.lanes ≠ [] →
      step.pre.pending.contains x = false →
      step.pre.pending.contains pred = false →
      step.result =
        .values [reduceResult rop (step.pre.laneVals x) step.pre.group.lanes] := by
  intro dispatch s body uniform
  induction dispatch, s, body, uniform using perfExecBody_rect with
  | case1 dispatch s uniform =>
      intro step hmem rop x pred lane out handler hop huni hne hfreeX hfreePred
      rw [perfExecBody_nil2] at hmem
      exact (List.not_mem_nil hmem).elim
  | case2 dispatch s instr rest uniform ih =>
      intro step hmem rop x pred lane out handler hop huni hne hfreeX hfreePred
      obtain ⟨next, heq⟩ :=
        perfTrace_execOp_aux dispatch s (.op instr :: rest) uniform step hmem
      rw [perfExecBody_op2] at hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with hstep | hmem
      · have hfold := evaluateSubgroup_reduceFold step.pre rop x pred lane
          handler hne hfreeX hfreePred
        rw [hop, perfExecOp_subgroup_eq] at heq
        by_cases hc : ((!step.uniform) = true)
        · rw [huni] at hc
          simp only [Bool.not_true] at hc
          cases hc
        · rw [if_neg hc] at heq
          rw [hfold, forceElse_some] at heq
          simp only [Prod.mk.injEq] at heq
          exact heq.2.symm
      · exact ih _ hmem _ _ _ _ _ _ hop huni hne hfreeX hfreePred
  | case3 dispatch s cond thenB elseB rest uniform hcond ih_then ih_rest =>
      intro step hmem rop x pred lane out handler hop huni hne hfreeX hfreePred
      rw [perfExecBody_branchTrue _ _ _ _ _ _ _ hcond] at hmem
      simp only [List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact ih_then _ hmem _ _ _ _ _ _ hop huni hne hfreeX hfreePred
      · exact ih_rest _ hmem _ _ _ _ _ _ hop huni hne hfreeX hfreePred
  | case4 dispatch s cond thenB elseB rest uniform hcond ih_else ih_rest =>
      intro step hmem rop x pred lane out handler hop huni hne hfreeX hfreePred
      rw [perfExecBody_branchFalse _ _ _ _ _ _ _ hcond] at hmem
      simp only [List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact ih_else _ hmem _ _ _ _ _ _ hop huni hne hfreeX hfreePred
      · exact ih_rest _ hmem _ _ _ _ _ _ hop huni hne hfreeX hfreePred

theorem perfRun_scan_aux : ∀ (dispatch : AccelDispatchState)
    (s : PerfState) (body : PerfBody) (uniform : Bool),
    ∀ step ∈ (perfExecBody dispatch s body uniform).2,
    ∀ (rop : PerfReduceOp) (x pred lane out handler : Nat),
      step.op = .subgroup (.scan rop) x pred lane out handler →
      step.uniform = true → step.pre.group.lanes ≠ [] →
      step.pre.pending.contains x = false →
      step.pre.pending.contains pred = false →
      step.result =
        .values (scanResult rop (step.pre.laneVals x) step.pre.group.lanes) := by
  intro dispatch s body uniform
  induction dispatch, s, body, uniform using perfExecBody_rect with
  | case1 dispatch s uniform =>
      intro step hmem rop x pred lane out handler hop huni hne hfreeX hfreePred
      rw [perfExecBody_nil2] at hmem
      exact (List.not_mem_nil hmem).elim
  | case2 dispatch s instr rest uniform ih =>
      intro step hmem rop x pred lane out handler hop huni hne hfreeX hfreePred
      obtain ⟨next, heq⟩ :=
        perfTrace_execOp_aux dispatch s (.op instr :: rest) uniform step hmem
      rw [perfExecBody_op2] at hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with hstep | hmem
      · have hfold := evaluateSubgroup_scanFold step.pre rop x pred lane
          handler hne hfreeX hfreePred
        rw [hop, perfExecOp_subgroup_eq] at heq
        by_cases hc : ((!step.uniform) = true)
        · rw [huni] at hc
          simp only [Bool.not_true] at hc
          cases hc
        · rw [if_neg hc] at heq
          rw [hfold, forceElse_some] at heq
          simp only [Prod.mk.injEq] at heq
          exact heq.2.symm
      · exact ih _ hmem _ _ _ _ _ _ hop huni hne hfreeX hfreePred
  | case3 dispatch s cond thenB elseB rest uniform hcond ih_then ih_rest =>
      intro step hmem rop x pred lane out handler hop huni hne hfreeX hfreePred
      rw [perfExecBody_branchTrue _ _ _ _ _ _ _ hcond] at hmem
      simp only [List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact ih_then _ hmem _ _ _ _ _ _ hop huni hne hfreeX hfreePred
      · exact ih_rest _ hmem _ _ _ _ _ _ hop huni hne hfreeX hfreePred
  | case4 dispatch s cond thenB elseB rest uniform hcond ih_else ih_rest =>
      intro step hmem rop x pred lane out handler hop huni hne hfreeX hfreePred
      rw [perfExecBody_branchFalse _ _ _ _ _ _ _ hcond] at hmem
      simp only [List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact ih_else _ hmem _ _ _ _ _ _ hop huni hne hfreeX hfreePred
      · exact ih_rest _ hmem _ _ _ _ _ _ hop huni hne hfreeX hfreePred

/-- Reordering the lanes changes the scan: the lane order is the determinant,
    never a fast-math reassociation. -/
theorem perfScan_order_contrast :
    ∃ (lanes : List Nat) (values : Nat → Nat) (rop : PerfReduceOp),
      lanes ≠ [] ∧
      scanResult rop values lanes ≠ scanResult rop values lanes.reverse := by
  refine ⟨[0, 1, 2], fun lane => lane, .add, List.cons_ne_nil _ _, ?_⟩
  have h1 : scanResult .add (fun lane => lane) [0, 1, 2] = [0, 1, 3] := rfl
  have h2 : scanResult .add (fun lane => lane) ([0, 1, 2].reverse) = [2, 3, 3] :=
    rfl
  rw [h1, h2]
  intro h
  have h0 := (List.cons.inj h).1
  omega

theorem perfRun_reduceDeterministic : PerfReduceDeterministicAussage := by
  refine ⟨?_, ?_, perfScan_order_contrast⟩
  · intro dispatch s body final trace hexec step rop x pred lane out handler
      hmem hop huni hne hfreeX hfreePred
    have htr : trace = (perfExecBody dispatch s body true).2 :=
      (congrArg Prod.snd hexec).symm
    rw [htr] at hmem
    exact perfRun_reduce_aux dispatch s body true step hmem rop x pred lane
      out handler hop huni hne hfreeX hfreePred
  · intro dispatch s body final trace hexec step rop x pred lane out handler
      hmem hop huni hne hfreeX hfreePred
    have htr : trace = (perfExecBody dispatch s body true).2 :=
      (congrArg Prod.snd hexec).symm
    rw [htr] at hmem
    exact perfRun_scan_aux dispatch s body true step hmem rop x pred lane
      out handler hop huni hne hfreeX hfreePred

theorem perfRun_grid : PerfGridBarrierAussage := by
  refine ⟨?_, perfCheck_nonResidentGrid⟩
  intro dispatch s body final trace hexec hcoop hres step hmem hop
  have htr : trace = (perfExecBody dispatch s body true).2 :=
    (congrArg Prod.snd hexec).symm
  rw [htr] at hmem
  exact perfRun_grid_aux dispatch s body true hcoop hres step hmem hop

theorem perfRun_cost : PerfCostAussage := by
  intro kernel dispatch s body bound hcb hacc final trace hexec
  have htr : trace = (perfExecBody dispatch s body true).2 :=
    (congrArg Prod.snd hexec).symm
  rw [htr]
  have hle := perfCheck_accepted_cost kernel dispatch body bound hcb hacc
  have hrun := perfRunCost_le_bodyCost_aux dispatch s body true
  omega

end Gabbro.Core.Ast.LowLevel.PerfCells
