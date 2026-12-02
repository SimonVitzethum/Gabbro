module

public import Core.Ast.LowLevel.Accel.KernelRuns.GridDrfScStrip
public import Core.Ast.LowLevel.Accel.PerfCells.Checker
public import Core.Ast.LowLevel.Accel.PerfCells.Kernels
public import Core.Ast.LowLevel.Accel.PerfCells.Body

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

theorem perfBodyRaceFree_writes (body : PerfBody) :
    perfBodyRaceFree body = true → perfBodyWrites body = [] := by
  intro h
  have hne : (perfBodyWrites body = []) ≠ false := by
    intro hfalse
    have hdec : perfBodyRaceFree body = false := by
      simp only [perfBodyRaceFree, hfalse, decide_false]
    rw [hdec] at h
    cases h
  cases hw : perfBodyWrites body with
  | nil => rfl
  | cons x xs =>
      exfalso
      apply hne
      simp [hw]

theorem perfOpWrites_eq_nil_of_bodyWrites_op (instr : PerfCellInstruction)
    (rest : PerfBody) :
    perfBodyWrites (.op instr :: rest) = [] → perfOpWrites instr = [] := by
  intro h
  simp only [perfBodyWrites] at h
  exact (List.append_eq_nil_iff.mp h).1

theorem perfBodyWrites_eq_nil_of_bodyWrites_op_rest (instr : PerfCellInstruction)
    (rest : PerfBody) :
    perfBodyWrites (.op instr :: rest) = [] → perfBodyWrites rest = [] := by
  intro h
  simp only [perfBodyWrites] at h
  exact (List.append_eq_nil_iff.mp h).2

theorem perfBodyWrites_eq_nil_branch_then (cond : BranchCondition)
    (thenB elseB rest : PerfBody) :
    perfBodyWrites (.branch cond thenB elseB :: rest) = [] →
      perfBodyWrites thenB = [] := by
  intro h
  simp only [perfBodyWrites] at h
  have h₁ := (List.append_eq_nil_iff.mp h).1
  exact (List.append_eq_nil_iff.mp h₁).1

theorem perfBodyWrites_eq_nil_branch_else (cond : BranchCondition)
    (thenB elseB rest : PerfBody) :
    perfBodyWrites (.branch cond thenB elseB :: rest) = [] →
      perfBodyWrites elseB = [] := by
  intro h
  simp only [perfBodyWrites] at h
  have h₁ := (List.append_eq_nil_iff.mp h).1
  exact (List.append_eq_nil_iff.mp h₁).2

theorem perfBodyWrites_eq_nil_branch_rest (cond : BranchCondition)
    (thenB elseB rest : PerfBody) :
    perfBodyWrites (.branch cond thenB elseB :: rest) = [] →
      perfBodyWrites rest = [] := by
  intro h
  simp only [perfBodyWrites] at h
  exact (List.append_eq_nil_iff.mp h).2

theorem perfOpIssue_none_of_writes_nil (instr : PerfCellInstruction) :
    perfOpWrites instr = [] → perfOpIssue instr = none := by
  intro h
  unfold perfOpWrites at h
  cases hi : perfOpIssue instr with
  | none => rfl
  | some p =>
      rw [hi] at h
      cases p with
      | mk t d =>
          simp only at h
          cases h

end Gabbro.Core.Ast.LowLevel.AccelRuns
