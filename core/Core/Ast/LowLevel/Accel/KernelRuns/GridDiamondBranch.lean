module

public import Core.Ast.LowLevel.Accel.KernelRuns.GridDiamondJoints

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

/-- Joining two branch remainders after commuting the lanes. -/
theorem gridDiamond_branch_branch_join (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lanes : List GridLane)
    (mem : Nat → Nat) (i j : Nat) (hij : i ≠ j)
    (laneA laneB : GridLane) (restA restB : GridRest)
    (hgetA : gridGetLane lanes i = some laneA)
    (hgetB : gridGetLane lanes j = some laneB)
    (hA : gridSingleStep dispatch spaceOf laneA mem =
      some ({ id := laneA.id, state := laneA.state, rest := restA },
        none, [], mem))
    (hB : gridSingleStep dispatch spaceOf laneB mem =
      some ({ id := laneB.id, state := laneB.state, rest := restB },
        none, [], mem)) :
    ∃ (mid : GridState),
      GridStep dispatch spaceOf
        ⟨gridSetLane lanes i
          { id := laneA.id, state := laneA.state, rest := restA }, mem⟩ mid
        (.branchStep j) [] ∧
      GridStep dispatch spaceOf
        ⟨gridSetLane lanes j
          { id := laneB.id, state := laneB.state, rest := restB }, mem⟩ mid
        (.branchStep i) [] := by
  refine ⟨⟨gridSetLane (gridSetLane lanes i
    { id := laneA.id, state := laneA.state, rest := restA }) j
    { id := laneB.id, state := laneB.state, rest := restB }, mem⟩, ?_, ?_⟩
  · have hgetB' : gridGetLane (gridSetLane lanes i
        { id := laneA.id, state := laneA.state, rest := restA }) j =
        some laneB := by
      rw [gridGetLane_setLane_other _ _ _ _ hij]
      exact hgetB
    exact GridStep.branch hgetB' hB
  · have hgetA' : gridGetLane (gridSetLane lanes j
        { id := laneB.id, state := laneB.state, rest := restB }) i =
        some laneA := by
      rw [gridGetLane_setLane_other _ _ _ _ (fun heq => hij heq.symm)]
      exact hgetA
    have s2 : GridStep dispatch spaceOf ⟨gridSetLane lanes j
        { id := laneB.id, state := laneB.state, rest := restB }, mem⟩
        ⟨gridSetLane (gridSetLane lanes j
          { id := laneB.id, state := laneB.state, rest := restB }) i
          { id := laneA.id, state := laneA.state, rest := restA }, mem⟩
        (.branchStep i) [] :=
      GridStep.branch hgetA' hA
    have hcomm := gridSetLane_comm lanes i j
      { id := laneA.id, state := laneA.state, rest := restA }
      { id := laneB.id, state := laneB.state, rest := restB } hij
    rw [← hcomm] at s2
    exact s2

/-- Two branch steps on different lanes commute. -/
theorem gridDiamond_branch_branch (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lanes : List GridLane)
    (mem : Nat → Nat) (i j : Nat) (hij : i ≠ j)
    (laneA laneB laneA' laneB' : GridLane)
    (evsA evsB : List KernelMemEvent) (memA memB : Nat → Nat)
    (hgetA : gridGetLane lanes i = some laneA)
    (hgetB : gridGetLane lanes j = some laneB)
    (hstepA : gridSingleStep dispatch spaceOf laneA mem =
      some (laneA', none, evsA, memA))
    (hstepB : gridSingleStep dispatch spaceOf laneB mem =
      some (laneB', none, evsB, memB)) :
    ∃ (mid : GridState),
      GridStep dispatch spaceOf ⟨gridSetLane lanes i laneA', memA⟩ mid
        (.branchStep j) evsB ∧
      GridStep dispatch spaceOf ⟨gridSetLane lanes j laneB', memB⟩ mid
        (.branchStep i) evsA := by
  obtain ⟨condA, thenA, elseA, uA, tailA, hrestA⟩ :=
    gridSingleStep_branch_rest dispatch spaceOf laneA mem laneA' evsA memA
      hstepA
  obtain ⟨condB, thenB, elseB, uB, tailB, hrestB⟩ :=
    gridSingleStep_branch_rest dispatch spaceOf laneB mem laneB' evsB memB
      hstepB
  cases hsideA : perfCondHolds condA laneA.state with
  | true =>
      have hA0 := gridSingleStep_branchTrue_outcome dispatch spaceOf
        laneA mem condA thenA elseA uA tailA hrestA hsideA
      rw [hA0] at hstepA
      cases hstepA
      cases hsideB : perfCondHolds condB laneB.state with
      | true =>
          have hB0 := gridSingleStep_branchTrue_outcome dispatch spaceOf
            laneB mem condB thenB elseB uB tailB hrestB hsideB
          rw [hB0] at hstepB
          cases hstepB
          exact gridDiamond_branch_branch_join dispatch spaceOf lanes mem
            i j hij laneA laneB
            ((thenA.map fun stmt => (stmt, (uA && condA.uniform))) ++ tailA)
            ((thenB.map fun stmt => (stmt, (uB && condB.uniform))) ++ tailB)
            hgetA hgetB hA0 hB0
      | false =>
          have hB0 := gridSingleStep_branchFalse_outcome dispatch spaceOf
            laneB mem condB thenB elseB uB tailB hrestB hsideB
          rw [hB0] at hstepB
          cases hstepB
          exact gridDiamond_branch_branch_join dispatch spaceOf lanes mem
            i j hij laneA laneB
            ((thenA.map fun stmt => (stmt, (uA && condA.uniform))) ++ tailA)
            ((elseB.map fun stmt => (stmt, (uB && condB.uniform))) ++ tailB)
            hgetA hgetB hA0 hB0
  | false =>
      have hA0 := gridSingleStep_branchFalse_outcome dispatch spaceOf
        laneA mem condA thenA elseA uA tailA hrestA hsideA
      rw [hA0] at hstepA
      cases hstepA
      cases hsideB : perfCondHolds condB laneB.state with
      | true =>
          have hB0 := gridSingleStep_branchTrue_outcome dispatch spaceOf
            laneB mem condB thenB elseB uB tailB hrestB hsideB
          rw [hB0] at hstepB
          cases hstepB
          exact gridDiamond_branch_branch_join dispatch spaceOf lanes mem
            i j hij laneA laneB
            ((elseA.map fun stmt => (stmt, (uA && condA.uniform))) ++ tailA)
            ((thenB.map fun stmt => (stmt, (uB && condB.uniform))) ++ tailB)
            hgetA hgetB hA0 hB0
      | false =>
          have hB0 := gridSingleStep_branchFalse_outcome dispatch spaceOf
            laneB mem condB thenB elseB uB tailB hrestB hsideB
          rw [hB0] at hstepB
          cases hstepB
          exact gridDiamond_branch_branch_join dispatch spaceOf lanes mem
            i j hij laneA laneB
            ((elseA.map fun stmt => (stmt, (uA && condA.uniform))) ++ tailA)
            ((elseB.map fun stmt => (stmt, (uB && condB.uniform))) ++ tailB)
            hgetA hgetB hA0 hB0

/-- One operation step and one branch step on different lanes commute. -/
theorem gridDiamond_single_branch (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lanes : List GridLane)
    (mem : Nat → Nat) (i j : Nat) (hij : i ≠ j)
    (laneA laneB laneA' laneB' : GridLane)
    (stepA : PerfStep) (evsA evsB : List KernelMemEvent)
    (memA memB : Nat → Nat)
    (hgetA : gridGetLane lanes i = some laneA)
    (hgetB : gridGetLane lanes j = some laneB)
    (hstepA : gridSingleStep dispatch spaceOf laneA mem =
      some (laneA', some stepA, evsA, memA))
    (hstepB : gridSingleStep dispatch spaceOf laneB mem =
      some (laneB', none, evsB, memB)) :
    ∃ (mid : GridState),
      GridStep dispatch spaceOf ⟨gridSetLane lanes i laneA', memA⟩ mid
        (.branchStep j) evsB ∧
      GridStep dispatch spaceOf ⟨gridSetLane lanes j laneB', memB⟩ mid
        (.single i stepA) evsA := by
  obtain ⟨condB, thenB, elseB, uB, tailB, hrestB⟩ :=
    gridSingleStep_branch_rest dispatch spaceOf laneB mem laneB' evsB memB
      hstepB
  cases hsideB : perfCondHolds condB laneB.state with
  | true =>
      have hB0 := gridSingleStep_branchTrue_outcome dispatch spaceOf
        laneB mem condB thenB elseB uB tailB hrestB hsideB
      rw [hB0] at hstepB
      cases hstepB
      have hstepB' := gridSingleStep_branchTrue_outcome dispatch spaceOf
        laneB memA condB thenB elseB uB tailB hrestB hsideB
      refine ⟨⟨gridSetLane (gridSetLane lanes i laneA') j
        { id := laneB.id, state := laneB.state, rest := ((thenB.map fun stmt => (stmt, (uB && condB.uniform))) ++ tailB) },
        memA⟩, ?_, ?_⟩
      · have hgetB' : gridGetLane (gridSetLane lanes i laneA') j =
          some laneB := by
          rw [gridGetLane_setLane_other _ _ _ _ hij]
          exact hgetB
        exact GridStep.branch hgetB' hstepB'
      · have hgetA' : gridGetLane (gridSetLane lanes j
          { id := laneB.id, state := laneB.state, rest := ((thenB.map fun stmt => (stmt, (uB && condB.uniform))) ++ tailB) }) i =
          some laneA := by
          rw [gridGetLane_setLane_other _ _ _ _ (fun heq => hij heq.symm)]
          exact hgetA
        have s2 : GridStep dispatch spaceOf ⟨gridSetLane lanes j
            { id := laneB.id, state := laneB.state, rest := ((thenB.map fun stmt => (stmt, (uB && condB.uniform))) ++ tailB) }, mem⟩
            ⟨gridSetLane (gridSetLane lanes j
              { id := laneB.id, state := laneB.state, rest := ((thenB.map fun stmt => (stmt, (uB && condB.uniform))) ++ tailB) }) i laneA', memA⟩
            (.single i stepA) evsA :=
          GridStep.single hgetA' hstepA
        have hcomm := gridSetLane_comm lanes i j laneA'
          { id := laneB.id, state := laneB.state, rest := ((thenB.map fun stmt => (stmt, (uB && condB.uniform))) ++ tailB) } hij
        rw [← hcomm] at s2
        exact s2
  | false =>
      have hB0 := gridSingleStep_branchFalse_outcome dispatch spaceOf
        laneB mem condB thenB elseB uB tailB hrestB hsideB
      rw [hB0] at hstepB
      cases hstepB
      have hstepB' := gridSingleStep_branchFalse_outcome dispatch spaceOf
        laneB memA condB thenB elseB uB tailB hrestB hsideB
      refine ⟨⟨gridSetLane (gridSetLane lanes i laneA') j
        { id := laneB.id, state := laneB.state, rest := ((elseB.map fun stmt => (stmt, (uB && condB.uniform))) ++ tailB) },
        memA⟩, ?_, ?_⟩
      · have hgetB' : gridGetLane (gridSetLane lanes i laneA') j =
          some laneB := by
          rw [gridGetLane_setLane_other _ _ _ _ hij]
          exact hgetB
        exact GridStep.branch hgetB' hstepB'
      · have hgetA' : gridGetLane (gridSetLane lanes j
          { id := laneB.id, state := laneB.state, rest := ((elseB.map fun stmt => (stmt, (uB && condB.uniform))) ++ tailB) }) i =
          some laneA := by
          rw [gridGetLane_setLane_other _ _ _ _ (fun heq => hij heq.symm)]
          exact hgetA
        have s2 : GridStep dispatch spaceOf ⟨gridSetLane lanes j
            { id := laneB.id, state := laneB.state, rest := ((elseB.map fun stmt => (stmt, (uB && condB.uniform))) ++ tailB) }, mem⟩
            ⟨gridSetLane (gridSetLane lanes j
              { id := laneB.id, state := laneB.state, rest := ((elseB.map fun stmt => (stmt, (uB && condB.uniform))) ++ tailB) }) i laneA', memA⟩
            (.single i stepA) evsA :=
          GridStep.single hgetA' hstepA
        have hcomm := gridSetLane_comm lanes i j laneA'
          { id := laneB.id, state := laneB.state, rest := ((elseB.map fun stmt => (stmt, (uB && condB.uniform))) ++ tailB) } hij
        rw [← hcomm] at s2
        exact s2

/-- One branch and one operation step on different lanes commute. -/
theorem gridDiamond_branch_single (dispatch : AccelDispatchState)
    (spaceOf : Nat → AccelMemClass) (lanes : List GridLane)
    (mem : Nat → Nat) (i j : Nat) (hij : i ≠ j)
    (laneA laneB laneA' laneB' : GridLane)
    (stepB : PerfStep) (evsA evsB : List KernelMemEvent)
    (memA memB : Nat → Nat)
    (hgetA : gridGetLane lanes i = some laneA)
    (hgetB : gridGetLane lanes j = some laneB)
    (hstepA : gridSingleStep dispatch spaceOf laneA mem =
      some (laneA', none, evsA, memA))
    (hstepB : gridSingleStep dispatch spaceOf laneB mem =
      some (laneB', some stepB, evsB, memB)) :
    ∃ (mid : GridState),
      GridStep dispatch spaceOf ⟨gridSetLane lanes i laneA', memA⟩ mid
        (.single j stepB) evsB ∧
      GridStep dispatch spaceOf ⟨gridSetLane lanes j laneB', memB⟩ mid
        (.branchStep i) evsA := by
  obtain ⟨condA, thenA, elseA, uA, tailA, hrestA⟩ :=
    gridSingleStep_branch_rest dispatch spaceOf laneA mem laneA' evsA memA
      hstepA
  obtain ⟨instrB, uB, tailB, hrestB, hwaitB, hEvB, hMemB⟩ :=
    gridSingleStep_some_op_eq dispatch spaceOf laneB mem laneB' stepB evsB
      memB hstepB
  cases hsideA : perfCondHolds condA laneA.state with
  | true =>
      have hA0 := gridSingleStep_branchTrue_outcome dispatch spaceOf
        laneA mem condA thenA elseA uA tailA hrestA hsideA
      rw [hA0] at hstepA
      cases hstepA
      have hstepA' := gridSingleStep_branchTrue_outcome dispatch spaceOf
        laneA memB condA thenA elseA uA tailA hrestA hsideA
      refine ⟨⟨gridSetLane (gridSetLane lanes i
        { id := laneA.id, state := laneA.state, rest := ((thenA.map fun stmt => (stmt, (uA && condA.uniform))) ++ tailA) })
        j laneB', memB⟩, ?_, ?_⟩
      · have hgetB' : gridGetLane (gridSetLane lanes i
          { id := laneA.id, state := laneA.state, rest := ((thenA.map fun stmt => (stmt, (uA && condA.uniform))) ++ tailA) }) j =
          some laneB := by
          rw [gridGetLane_setLane_other _ _ _ _ hij]
          exact hgetB
        exact GridStep.single hgetB' hstepB
      · have hgetA' : gridGetLane (gridSetLane lanes j laneB') i =
          some laneA := by
          rw [gridGetLane_setLane_other _ _ _ _ (fun heq => hij heq.symm)]
          exact hgetA
        have s2 : GridStep dispatch spaceOf ⟨gridSetLane lanes j laneB', memB⟩
            ⟨gridSetLane (gridSetLane lanes j laneB') i
              { id := laneA.id, state := laneA.state, rest := ((thenA.map fun stmt => (stmt, (uA && condA.uniform))) ++ tailA) }, memB⟩
            (.branchStep i) [] :=
          GridStep.branch hgetA' hstepA'
        have hcomm := gridSetLane_comm lanes i j
          { id := laneA.id, state := laneA.state, rest := ((thenA.map fun stmt => (stmt, (uA && condA.uniform))) ++ tailA) }
          laneB' hij
        rw [← hcomm] at s2
        exact s2
  | false =>
      have hA0 := gridSingleStep_branchFalse_outcome dispatch spaceOf
        laneA mem condA thenA elseA uA tailA hrestA hsideA
      rw [hA0] at hstepA
      cases hstepA
      have hstepA' := gridSingleStep_branchFalse_outcome dispatch spaceOf
        laneA memB condA thenA elseA uA tailA hrestA hsideA
      refine ⟨⟨gridSetLane (gridSetLane lanes i
        { id := laneA.id, state := laneA.state, rest := ((elseA.map fun stmt => (stmt, (uA && condA.uniform))) ++ tailA) })
        j laneB', memB⟩, ?_, ?_⟩
      · have hgetB' : gridGetLane (gridSetLane lanes i
          { id := laneA.id, state := laneA.state, rest := ((elseA.map fun stmt => (stmt, (uA && condA.uniform))) ++ tailA) }) j =
          some laneB := by
          rw [gridGetLane_setLane_other _ _ _ _ hij]
          exact hgetB
        exact GridStep.single hgetB' hstepB
      · have hgetA' : gridGetLane (gridSetLane lanes j laneB') i =
          some laneA := by
          rw [gridGetLane_setLane_other _ _ _ _ (fun heq => hij heq.symm)]
          exact hgetA
        have s2 : GridStep dispatch spaceOf ⟨gridSetLane lanes j laneB', memB⟩
            ⟨gridSetLane (gridSetLane lanes j laneB') i
              { id := laneA.id, state := laneA.state, rest := ((elseA.map fun stmt => (stmt, (uA && condA.uniform))) ++ tailA) }, memB⟩
            (.branchStep i) [] :=
          GridStep.branch hgetA' hstepA'
        have hcomm := gridSetLane_comm lanes i j
          { id := laneA.id, state := laneA.state, rest := ((elseA.map fun stmt => (stmt, (uA && condA.uniform))) ++ tailA) }
          laneB' hij
        rw [← hcomm] at s2
        exact s2

end Gabbro.Core.Ast.LowLevel.AccelRuns
