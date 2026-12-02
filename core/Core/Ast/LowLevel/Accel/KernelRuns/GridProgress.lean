module

public import Core.Ast.LowLevel.Accel.KernelRuns.GridDrfSc
public import Core.Ast.LowLevel.Accel.PerfCells.Checker
public import Core.Ast.LowLevel.Accel.PerfCells.Kernels
public import Core.Ast.LowLevel.Accel.PerfCells.Runs
public import Core.Ast.LowLevel.Accel.PerfCells.Meaning
public import Core.Ast.LowLevel.Accel.PerfCells.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

/-- Hardware fairness for one run: the dispatch runs the kernel
    cooperatively with every group of the grid resident, so no admitted
    grid barrier can wait forever. The premise belongs to the single run
    it speaks about, and to this progress leg only. -/
def GridFairness (dispatch : AccelDispatchState) (g : GridState) : Prop :=
  dispatch.cooperative = true ∧
  ∀ lane ∈ g.lanes, lane.state.groupCount ≤ dispatch.residentGroups

/-- A cluster barrier head names its buffers: only the cluster barrier
    instruction passes the barrier test. -/
theorem isClusterBarrier_some (instr : PerfCellInstruction)
    (h : isClusterBarrier instr = true) :
    ∃ buf out handler, instr = .cluster .barrier buf out handler := by
  cases instr with
  | subgroup a b c d e f =>
      simp only [isClusterBarrier] at h
      cases h
  | fma a b c d e =>
      simp only [isClusterBarrier] at h
      cases h
  | asyncCopy k s d t hh =>
      simp only [isClusterBarrier] at h
      cases h
  | asyncWait t hh =>
      simp only [isClusterBarrier] at h
      cases h
  | cluster op a b c =>
      cases op with
      | barrier => exact ⟨a, b, c, rfl⟩
      | rank =>
          simp only [isClusterBarrier] at h
          cases h
      | shared =>
          simp only [isClusterBarrier] at h
          cases h
  | gridBarrier hh =>
      simp only [isClusterBarrier] at h
      cases h
  | wgmma f a b c t o hh =>
      simp only [isClusterBarrier] at h
      cases h
  | warpSplit p c s hh =>
      simp only [isClusterBarrier] at h
      cases h

/-- A grid barrier head names its handler. -/
theorem isGridBarrier_some (instr : PerfCellInstruction)
    (h : isGridBarrier instr = true) :
    ∃ handler, instr = .gridBarrier handler := by
  cases instr with
  | subgroup a b c d e f =>
      simp only [isGridBarrier] at h
      cases h
  | fma a b c d e =>
      simp only [isGridBarrier] at h
      cases h
  | asyncCopy k s d t hh =>
      simp only [isGridBarrier] at h
      cases h
  | asyncWait t hh =>
      simp only [isGridBarrier] at h
      cases h
  | cluster op a b c =>
      simp only [isGridBarrier] at h
      cases h
  | gridBarrier hh => exact ⟨hh, rfl⟩
  | wgmma f a b c t o hh =>
      simp only [isGridBarrier] at h
      cases h
  | warpSplit p c s hh =>
      simp only [isGridBarrier] at h
      cases h

/-- One lane driven on its own reaches its next barrier head or the end:
    other lanes never touch its remainder, and every non-barrier head steps
    with a strictly smaller remainder. Fuel is its own remainder size. -/
theorem gridLane_reaches_barrierOrEnd_aux (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (n : Nat) :
    ∀ (g : GridState) (i : Nat) (lane : GridLane),
    gridGetLane g.lanes i = some lane →
    gridRestSize lane.rest ≤ n →
    ∃ (fin : GridState) (r : List (GridStepLabel × List KernelMemEvent))
      (lane' : GridLane),
      GridRun dispatch spaceOf g fin r ∧
      gridGetLane fin.lanes i = some lane' ∧ lane'.id = lane.id ∧
      (lane'.rest = [] ∨ ∃ instr, laneBarrierInstr lane' = some instr) := by
  induction n with
  | zero =>
      intro g i lane hget hle
      have hempty : lane.rest = [] := by
        cases h : lane.rest with
        | nil => rfl
        | cons head tail =>
            rw [h] at hle
            rcases head with ⟨stmt, u⟩
            cases stmt with
            | op instr =>
                simp only [gridRestSize, gridUntag, perfBodySize] at hle
                omega
            | branch cond thenB elseB =>
                simp only [gridRestSize, gridUntag, perfBodySize] at hle
                omega
      exact ⟨g, [], lane, GridRun.done _, hget, rfl, Or.inl hempty⟩
  | succ n ih =>
      intro g i lane hget hle
      cases hrest : lane.rest with
      | nil =>
          exact ⟨g, [], lane, GridRun.done _, hget, rfl, Or.inl hrest⟩
      | cons head tail =>
          by_cases hwait : isWaitingHead head = true
          · have hlane : laneBarrierInstr lane = laneBarrierHead head := by
              have h1 : laneBarrierInstr lane =
                  laneBarrierAux lane.rest := rfl
              have hcons : laneBarrierAux (head :: tail) =
                  laneBarrierHead head := rfl
              rw [h1, hrest, hcons]
            have hbar : ∃ instr, laneBarrierInstr lane = some instr := by
              cases hhead : laneBarrierHead head with
              | none =>
                  have hfalse : isWaitingHead head = false := by
                    simp only [isWaitingHead, hhead, Option.isSome_none]
                  rw [hfalse] at hwait
                  cases hwait
              | some instr => exact ⟨instr, hlane.trans hhead⟩
            exact ⟨g, [], lane, GridRun.done _, hget, rfl, Or.inr hbar⟩
          · have hwait' : isWaitingHead head = false := by
              cases hwt : isWaitingHead head with
              | true => exact (hwait hwt).elim
              | false => rfl
            rcases head with ⟨stmt, u⟩
            have hrest' : lane.rest = ((stmt, u) :: tail) := hrest
            cases stmt with
            | op instr =>
                obtain ⟨state', step, evs, mem', hstep⟩ :=
                  gridSingleStep_restOp dispatch spaceOf lane g.mem instr
                    u tail hrest' hwait'
                have hlen := gridGetLane_some_length g.lanes i lane hget
                have hsize : gridRestSize
                    ({ lane with state := state', rest := tail } :
                      GridLane).rest ≤ n := by
                  have hlt := gridSingleStep_sizeLt dispatch spaceOf lane
                    g.mem { lane with state := state', rest := tail }
                    (some step) evs mem' hstep
                  omega
                have hget' : gridGetLane (gridSetLane g.lanes i
                    { lane with state := state', rest := tail }) i =
                    some { lane with state := state', rest := tail } :=
                  gridGetLane_setLane_same _ _ _ hlen
                have hgrid : GridStep dispatch spaceOf g
                    ⟨gridSetLane g.lanes i
                      { lane with state := state', rest := tail }, mem'⟩
                    (.single i step) evs :=
                  GridStep.single hget hstep
                obtain ⟨fin, r, lane'', hR, hget'', hid, hdone⟩ :=
                  ih ⟨gridSetLane g.lanes i
                    { lane with state := state', rest := tail }, mem'⟩ i
                    { lane with state := state', rest := tail } hget' hsize
                exact ⟨fin, (.single i step, evs) :: r, lane'',
                  GridRun.step hgrid hR, hget'', hid, hdone⟩
            | branch cond thenB elseB =>
                cases hside : perfCondHolds cond lane.state with
                | true =>
                    have hstep := gridSingleStep_restBranch dispatch
                      spaceOf lane g.mem cond thenB elseB u tail hside
                      hrest'
                    have hlen := gridGetLane_some_length g.lanes i lane hget
                    have hsize : gridRestSize
                        ({ lane with rest := (thenB.map fun stmt =>
                          (stmt, (u && cond.uniform))) ++ tail } :
                          GridLane).rest ≤ n := by
                      have hlt := gridSingleStep_sizeLt dispatch spaceOf
                        lane g.mem { lane with rest := (thenB.map
                          fun stmt => (stmt, (u && cond.uniform))) ++ tail }
                        none [] g.mem hstep
                      omega
                    have hget' : gridGetLane (gridSetLane g.lanes i
                        { lane with rest := (thenB.map fun stmt =>
                          (stmt, (u && cond.uniform))) ++ tail }) i =
                        some { lane with rest := (thenB.map fun stmt =>
                          (stmt, (u && cond.uniform))) ++ tail } :=
                      gridGetLane_setLane_same _ _ _ hlen
                    have hgrid : GridStep dispatch spaceOf g
                        ⟨gridSetLane g.lanes i
                          { lane with rest := (thenB.map fun stmt =>
                            (stmt, (u && cond.uniform))) ++ tail },
                          g.mem⟩ (.branchStep i) [] :=
                      GridStep.branch hget hstep
                    obtain ⟨fin, r, lane'', hR, hget'', hid, hdone⟩ :=
                      ih ⟨gridSetLane g.lanes i
                        { lane with rest := (thenB.map fun stmt =>
                          (stmt, (u && cond.uniform))) ++ tail },
                        g.mem⟩ i
                        { lane with rest := (thenB.map fun stmt =>
                          (stmt, (u && cond.uniform))) ++ tail } hget' hsize
                    exact ⟨fin, (.branchStep i, []) :: r, lane'',
                      GridRun.step hgrid hR, hget'', hid, hdone⟩
                | false =>
                    have hstep := gridSingleStep_restBranchFalse dispatch
                      spaceOf lane g.mem cond thenB elseB u tail hside
                      hrest'
                    have hlen := gridGetLane_some_length g.lanes i lane hget
                    have hsize : gridRestSize
                        ({ lane with rest := (elseB.map fun stmt =>
                          (stmt, (u && cond.uniform))) ++ tail } :
                          GridLane).rest ≤ n := by
                      have hlt := gridSingleStep_sizeLt dispatch spaceOf
                        lane g.mem { lane with rest := (elseB.map
                          fun stmt => (stmt, (u && cond.uniform))) ++ tail }
                        none [] g.mem hstep
                      omega
                    have hget' : gridGetLane (gridSetLane g.lanes i
                        { lane with rest := (elseB.map fun stmt =>
                          (stmt, (u && cond.uniform))) ++ tail }) i =
                        some { lane with rest := (elseB.map fun stmt =>
                          (stmt, (u && cond.uniform))) ++ tail } :=
                      gridGetLane_setLane_same _ _ _ hlen
                    have hgrid : GridStep dispatch spaceOf g
                        ⟨gridSetLane g.lanes i
                          { lane with rest := (elseB.map fun stmt =>
                            (stmt, (u && cond.uniform))) ++ tail },
                          g.mem⟩ (.branchStep i) [] :=
                      GridStep.branch hget hstep
                    obtain ⟨fin, r, lane'', hR, hget'', hid, hdone⟩ :=
                      ih ⟨gridSetLane g.lanes i
                        { lane with rest := (elseB.map fun stmt =>
                          (stmt, (u && cond.uniform))) ++ tail },
                        g.mem⟩ i
                        { lane with rest := (elseB.map fun stmt =>
                          (stmt, (u && cond.uniform))) ++ tail } hget' hsize
                    exact ⟨fin, (.branchStep i, []) :: r, lane'',
                      GridRun.step hgrid hR, hget'', hid, hdone⟩

/-- SIMT progress: every lane of an accepted convergent launch reaches its
    next barrier head or the end on its own; a group whose lanes all stand
    at the cluster barrier passes it with stepped outcomes; a grid-wide
    barrier passes the same way under the fairness premise of that leg.
    Reachability itself needs no fairness: only the joint grid passage uses
    it, through the residency of the dispatch. -/
def SimtProgressAussage : Prop :=
  ∀ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState)
    (body : PerfBody),
    perfKernelCheck kernel dispatch body = .accepted kernel →
    perfBodyConvergent body = true ∧
    ∀ (spaceOf : Nat → AccelMemClass) (ids : List KernelLaneId)
      (mkState : KernelLaneId → PerfState) (mem : Nat → Nat)
      (i : Nat) (lane : GridLane),
      gridGetLane (gridInitLanes ids mkState body) i = some lane →
      (∃ (fin : GridState)
        (r : List (GridStepLabel × List KernelMemEvent))
        (lane' : GridLane),
        GridRun dispatch spaceOf (gridInit ids mkState body mem) fin r ∧
        gridGetLane fin.lanes i = some lane' ∧ lane'.id = lane.id ∧
        (lane'.rest = [] ∨
          ∃ instr, laneBarrierInstr lane' = some instr)) ∧
      (∀ (grp : Nat) (g' : GridState) (lanes' : List GridLane),
        (∃ lane₀ ∈ g'.lanes, lane₀.id.group = grp ∧ lane₀.rest ≠ [] ∧
          ∃ instr, laneBarrierInstr lane₀ = some instr ∧
            isClusterBarrier instr = true) →
        (∀ lane₀ ∈ g'.lanes, lane₀.id.group = grp →
          lane₀.rest = [] ∨
            (∃ instr, laneBarrierInstr lane₀ = some instr ∧
              isClusterBarrier instr = true)) →
        lanes' = g'.lanes.map (gridGroupAdvance dispatch grp) →
        ∃ (evs : List KernelMemEvent),
          GridStep dispatch spaceOf g' ⟨lanes', g'.mem⟩
            (.groupBarrier grp) evs ∧
          ∀ lane₀ ∈ g'.lanes, ∀ instr,
            lane₀.id.group = grp →
            laneBarrierInstr lane₀ = some instr →
            isClusterBarrier instr = true →
            ∃ lane' ∈ lanes', lane'.id = lane₀.id ∧
              lane'.state.pc = lane₀.state.pc + 1) ∧
      (∀ (g' : GridState) (lanes' : List GridLane)
        (fair' : GridFairness dispatch g'),
        (∃ lane₀ ∈ g'.lanes, lane₀.rest ≠ [] ∧
          ∃ instr, laneBarrierInstr lane₀ = some instr ∧
            isGridBarrier instr = true) →
        (∀ lane₀ ∈ g'.lanes,
          lane₀.rest = [] ∨
            (∃ instr, laneBarrierInstr lane₀ = some instr ∧
              isGridBarrier instr = true)) →
        lanes' = g'.lanes.map (gridDeviceAdvance dispatch) →
        ∃ (evs : List KernelMemEvent),
          GridStep dispatch spaceOf g' ⟨lanes', g'.mem⟩ .gridBarrier evs ∧
          ∀ lane₀ ∈ g'.lanes, ∀ instr,
            laneBarrierInstr lane₀ = some instr →
            isGridBarrier instr = true →
            ∃ lane' ∈ lanes', lane'.id = lane₀.id ∧
              lane'.state.pc = lane₀.state.pc + 1)

theorem simtProgress : SimtProgressAussage := by
  intro kernel dispatch body hacc
  have hconv := perfCheck_accepted_convergent kernel dispatch body hacc
  refine ⟨hconv, ?_⟩
  intro spaceOf ids mkState mem i lane hget
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨fin, r, lane', hR, hget', hid, hdone⟩ :=
      gridLane_reaches_barrierOrEnd_aux dispatch spaceOf
        (gridRestSize lane.rest) (gridInit ids mkState body mem) i lane
        (by show gridGetLane (gridInit ids mkState body mem).lanes i =
          some lane; exact hget) (by omega)
    exact ⟨fin, r, lane', hR, hget', hid, hdone⟩
  · intro grp g' lanes' hex hall heq
    refine ⟨groupBarrierEvents g'.lanes grp,
      GridStep.groupBarrier hex hall heq, ?_⟩
    intro lane₀ hmem instr hgrp hbar hclus
    obtain ⟨buf, out, handler, rfl⟩ := isClusterBarrier_some instr hclus
    obtain ⟨tail, hrest⟩ := laneBarrierInstr_cons lane₀ _ hbar
    have hu : laneUniform lane₀ = true := by
      simp only [laneUniform, laneUniformAux, hrest]
    have hadm : clusterBarrierAdmissible [] = true := rfl
    have heval : evaluateClusterBarrier lane₀.state [] handler =
        some ({ lane₀.state with pc := lane₀.state.pc + 1 }, .stepped) := by
      simp only [evaluateClusterBarrier]
      rw [if_pos hadm]
    have hop : perfExecOp dispatch lane₀.state
        (.cluster .barrier buf out handler) (laneUniform lane₀) =
        ({ lane₀.state with pc := lane₀.state.pc + 1 }, .stepped) := by
      rw [perfExecOp_barrier_eq, hu]
      simp only [Bool.not_true, Bool.false_eq_true, if_false, heval,
        forceElse_some]
    have hpc : (perfExecOp dispatch lane₀.state
        (.cluster .barrier buf out handler)
        (laneUniform lane₀)).1.pc = lane₀.state.pc + 1 := by
      rw [hop]
    have hcond : lane₀.id.group = grp ∧
        isClusterBarrier (.cluster .barrier buf out handler) = true :=
      ⟨hgrp, hclus⟩
    have hadv := gridGroupAdvance_eq dispatch grp lane₀
      (.cluster .barrier buf out handler) hbar
    rw [if_pos hcond] at hadv
    refine ⟨gridGroupAdvance dispatch grp lane₀, ?_, ?_, ?_⟩
    · rw [heq]
      exact List.mem_map.mpr ⟨lane₀, hmem, rfl⟩
    · exact gridGroupAdvance_id dispatch grp lane₀
    · rw [hadv]
      exact hpc
  · intro g' lanes' fair' hex hall heq
    refine ⟨deviceBarrierEvents g'.lanes,
      GridStep.gridBarrier hex hall heq, ?_⟩
    intro lane₀ hmem instr hbar hgrid
    obtain ⟨handler, rfl⟩ := isGridBarrier_some instr hgrid
    have hadm : gridBarrierAdmissible dispatch
        lane₀.state.groupCount = true := by
      rw [gridBarrierAdmissible_iff]
      exact ⟨fair'.1, fair'.2 lane₀ hmem⟩
    have heval : evaluateGridBarrier dispatch lane₀.state handler =
        some ({ lane₀.state with pc := lane₀.state.pc + 1 }, .stepped) := by
      simp only [evaluateGridBarrier]
      rw [if_pos hadm]
    have hop : perfExecOp dispatch lane₀.state (.gridBarrier handler)
        (laneUniform lane₀) =
        ({ lane₀.state with pc := lane₀.state.pc + 1 }, .stepped) := by
      rw [perfExecOp_grid_eq, heval, forceElse_some]
    have hpc : (perfExecOp dispatch lane₀.state (.gridBarrier handler)
        (laneUniform lane₀)).1.pc = lane₀.state.pc + 1 := by
      rw [hop]
    have hcond : isGridBarrier (.gridBarrier handler) = true := hgrid
    have hadv := gridDeviceAdvance_eq dispatch lane₀
      (.gridBarrier handler) hbar
    rw [if_pos hcond] at hadv
    refine ⟨gridDeviceAdvance dispatch lane₀, ?_, ?_, ?_⟩
    · rw [heq]
      exact List.mem_map.mpr ⟨lane₀, hmem, rfl⟩
    · exact gridDeviceAdvance_id dispatch lane₀
    · rw [hadv]
      exact hpc

/-- The joint satisfiability: the accepted empty body over two lanes is
    fairly dispatched, and both lanes already stand at the end. No
    evaluated run serves as witness. -/
def SimtProgressErfuellbarAussage : Prop :=
  ∃ (mkState : KernelLaneId → PerfState) (mem : Nat → Nat),
    perfKernelCheck tripleKernel tripleDispatch [] =
      .accepted tripleKernel ∧
    GridFairness tripleDispatch
      (gridInit [⟨0, 0, 0⟩, ⟨0, 0, 1⟩] mkState [] mem) ∧
    ∀ (i : Nat) (lane : GridLane),
      gridGetLane (gridInitLanes [⟨0, 0, 0⟩, ⟨0, 0, 1⟩] mkState []) i =
        some lane →
      lane.rest = []

theorem simtProgress_erfuellbar : SimtProgressErfuellbarAussage := by
  refine ⟨fun _ => obsState, fun _ => 0, ?_, ?_, ?_⟩
  · exact perfCheck_staticAccept tripleKernel tripleDispatch 100 rfl rfl
      rfl rfl
  · refine ⟨rfl, ?_⟩
    intro lane hmem
    have hmap : gridInitLanes [⟨0, 0, 0⟩, ⟨0, 0, 1⟩]
        (fun _ => obsState) [] =
        [⟨⟨0, 0, 0⟩, obsState, []⟩,
          ⟨⟨0, 0, 1⟩, obsState, []⟩] := rfl
    have hmem' : lane ∈ gridInitLanes [⟨0, 0, 0⟩, ⟨0, 0, 1⟩]
        (fun _ => obsState) [] := hmem
    rw [hmap] at hmem'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
    rcases hmem' with rfl | rfl <;> decide
  · intro i lane hget
    have hmap : gridInitLanes [⟨0, 0, 0⟩, ⟨0, 0, 1⟩]
        (fun _ => obsState) [] =
        [⟨⟨0, 0, 0⟩, obsState, []⟩,
          ⟨⟨0, 0, 1⟩, obsState, []⟩] := rfl
    rw [hmap] at hget
    have hlen := gridGetLane_some_length _ _ _ hget
    have hlen2 : ([⟨⟨0, 0, 0⟩, obsState, []⟩,
        ⟨⟨0, 0, 1⟩, obsState, []⟩] : List GridLane).length = 2 := rfl
    rw [hlen2] at hlen
    have hi : i = 0 ∨ i = 1 := by omega
    have hget0 : gridGetLane [⟨⟨0, 0, 0⟩, obsState, []⟩,
        ⟨⟨0, 0, 1⟩, obsState, []⟩] 0 =
        some ⟨⟨0, 0, 0⟩, obsState, []⟩ := rfl
    have hget1 : gridGetLane [⟨⟨0, 0, 0⟩, obsState, []⟩,
        ⟨⟨0, 0, 1⟩, obsState, []⟩] 1 =
        some ⟨⟨0, 0, 1⟩, obsState, []⟩ := rfl
    rcases hi with rfl | rfl
    · rw [hget0] at hget
      cases hget
      rfl
    · rw [hget1] at hget
      cases hget
      rfl

/-- The refused counterprogram: a lane waiting on another lane of its own
    subgroup (a subgroup exchange under a lane-dependent branch) is refused
    by the checker, so no accepted run ever hangs on another lane. -/
def SimtCrossLaneRefusedAussage : Prop :=
  ∃ (kernel : PerfKernelDecl) (dispatch : AccelDispatchState)
    (body : PerfBody) (cond : BranchCondition),
    body = [.branch cond [.op (.subgroup .shuffle 0 1 2 3 7)] []] ∧
    cond.uniform = false ∧
    perfKernelCheck kernel dispatch body = .refused .nonConvergent

theorem simtCrossLane_refused : SimtCrossLaneRefusedAussage := by
  refine ⟨tripleKernel, tripleDispatch,
    [.branch (.laneLess 4) [.op (.subgroup .shuffle 0 1 2 3 7)] []],
    .laneLess 4, rfl, rfl, ?_⟩
  have hle : perfBodyCost [.branch (.laneLess 4)
      [.op (.subgroup .shuffle 0 1 2 3 7)] []] ≤ 100 := by
    simp only [perfBodyCost, perfOpCost]
    omega
  have hdisc : perfBodyDisciplined [.branch (.laneLess 4)
      [.op (.subgroup .shuffle 0 1 2 3 7)] []] = true := by
    simp only [perfBodyDisciplined, perfStmtsDisciplined, perfOpIssue,
      perfOpWait, perfOpReads]
    rfl
  have hconv : perfBodyConvergent [.branch (.laneLess 4)
      [.op (.subgroup .shuffle 0 1 2 3 7)] []] = false := by
    simp only [perfBodyConvergent, perfStmtsConvergent,
      perfOpNeedsConvergence]
    rfl
  have hstatic : perfStaticSizesOk tripleKernel = true := rfl
  have hisAcc : perfDecisionAccepted
      (kernelDecision tripleKernel.base) = true := rfl
  exact perfCheck_nonConvergent _ _ _ 100 rfl rfl hstatic hisAcc hle
    hdisc hconv

end Gabbro.Core.Ast.LowLevel.AccelRuns
