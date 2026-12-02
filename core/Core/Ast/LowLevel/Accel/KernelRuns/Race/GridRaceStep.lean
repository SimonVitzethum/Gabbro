module

public import Core.Ast.LowLevel.Accel.KernelRuns.Race.GridRaceSourceCore

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

theorem writeFreeRest_tail_op {instr : PerfCellInstruction} {u : Bool}
    {tail : GridRest} :
    WriteFreeRest ((.op instr, u) :: tail) → WriteFreeRest tail := by
  intro h
  cases h with
  | op _ ht => exact ht

theorem writeFreeRest_head_op {instr : PerfCellInstruction} {u : Bool}
    {tail : GridRest} :
    WriteFreeRest ((.op instr, u) :: tail) → perfOpWrites instr = [] := by
  intro h
  cases h with
  | op hw _ => exact hw

theorem writeFreeRest_tail_branch {cond : BranchCondition} {thenB elseB : PerfBody}
    {u : Bool} {tail : GridRest} :
    WriteFreeRest ((.branch cond thenB elseB, u) :: tail) → WriteFreeRest tail := by
  intro h
  cases h with
  | branch _ _ ht => exact ht

theorem writeFreeRest_branch_then {cond : BranchCondition} {thenB elseB : PerfBody}
    {u : Bool} {tail : GridRest} :
    WriteFreeRest ((.branch cond thenB elseB, u) :: tail) →
      perfBodyWrites thenB = [] := by
  intro h
  cases h with
  | branch hthen _ _ => exact hthen

theorem writeFreeRest_branch_else {cond : BranchCondition} {thenB elseB : PerfBody}
    {u : Bool} {tail : GridRest} :
    WriteFreeRest ((.branch cond thenB elseB, u) :: tail) →
      perfBodyWrites elseB = [] := by
  intro h
  cases h with
  | branch _ helse _ => exact helse

theorem writeFreeRest_branch_step {cond : BranchCondition} {thenB elseB : PerfBody}
    {u : Bool} {tail : GridRest} :
    WriteFreeRest ((.branch cond thenB elseB, u) :: tail) →
    WriteFreeRest
      ((thenB.map fun stmt => (stmt, u && cond.uniform)) ++ tail) ∧
    WriteFreeRest
      ((elseB.map fun stmt => (stmt, u && cond.uniform)) ++ tail) := by
  intro h
  have hthen := writeFreeRest_branch_then h
  have helse := writeFreeRest_branch_else h
  have htail := writeFreeRest_tail_branch h
  have hthenR : WriteFreeRest (gridTagRest thenB (u && cond.uniform)) :=
    writeFreeRest_gridTagRest hthen
  have helseR : WriteFreeRest (gridTagRest elseB (u && cond.uniform)) :=
    writeFreeRest_gridTagRest helse
  have hmapThen : (thenB.map fun stmt => (stmt, u && cond.uniform)) =
      gridTagRest thenB (u && cond.uniform) := by
    rw [gridTagRest_eq_map]
  have hmapElse : (elseB.map fun stmt => (stmt, u && cond.uniform)) =
      gridTagRest elseB (u && cond.uniform) := by
    rw [gridTagRest_eq_map]
  constructor
  · rw [hmapThen]
    exact writeFreeRest_append hthenR htail
  · rw [hmapElse]
    exact writeFreeRest_append helseR htail

end Gabbro.Core.Ast.LowLevel.AccelRuns
