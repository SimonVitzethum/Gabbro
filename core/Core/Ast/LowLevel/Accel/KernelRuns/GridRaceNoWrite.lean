module

public import Core.Ast.LowLevel.Accel.KernelRuns.GridRaceSource

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

theorem perfBodyWrites_nil_op_tail {body rest : PerfBody}
    {instr : PerfCellInstruction} :
    perfBodyWrites (instr :: rest ++ body) = [] →
    perfBodyWrites body = [] := by
  intro h
  simp only [perfBodyWrites] at h
  have hrest := (List.append_eq_nil_iff.mp h).2
  exact (List.append_eq_nil_iff.mp hrest).2

theorem perfBodyWrites_nil_of_cons {body rest : PerfBody}
    {instr : PerfCellInstruction} :
    perfBodyWrites (instr :: rest ++ body) = [] →
    perfOpWrites instr = [] := by
  intro h
  simp only [perfBodyWrites] at h
  exact (List.append_eq_nil_iff.mp h).1

theorem perfBodyWrites_nil_branch_tail {body rest thenB elseB : PerfBody}
    {cond : BranchCondition} :
    perfBodyWrites (.branch cond thenB elseB :: rest ++ body) = [] →
    perfBodyWrites body = [] := by
  intro h
  simp only [perfBodyWrites] at h
  exact (List.append_eq_nil_iff.mp h).2

theorem perfBodyWrites_nil_branch_thenB {body rest thenB elseB : PerfBody}
    {cond : BranchCondition} :
    perfBodyWrites (.branch cond thenB elseB :: rest ++ body) = [] →
    perfBodyWrites thenB = [] := by
  intro h
  simp only [perfBodyWrites] at h
  have h₁ := (List.append_eq_nil_iff.mp h).1
  exact (List.append_eq_nil_iff.mp h₁).1

theorem perfBodyWrites_nil_branch_elseB {body rest thenB elseB : PerfBody}
    {cond : BranchCondition} :
    perfBodyWrites (.branch cond thenB elseB :: rest ++ body) = [] →
    perfBodyWrites elseB = [] := by
  intro h
  simp only [perfBodyWrites] at h
  have h₁ := (List.append_eq_nil_iff.mp h).1
  exact (List.append_eq_nil_iff.mp h₁).2

theorem perfBodyWrites_nil_of_mem_tagBody {body : PerfBody} {stmt : PerfStmt}
    {u : Bool} :
    perfBodyWrites body = [] → (stmt, u) ∈ gridTagBody body →
    (match stmt with
     | .op instr => perfOpWrites instr = []
     | .branch _ thenB elseB => perfBodyWrites thenB = [] ∧ perfBodyWrites elseB = []) := by
  intro hw hmem
  induction body with
  | nil =>
      simp only [gridTagBody, List.not_mem_nil] at hmem
  | cons head tail ih =>
      simp only [gridTagBody, List.mem_cons] at hmem
      cases hmem with
      | inl heq =>
          cases heq
          cases stmt with
          | op instr =>
              exact perfOpWrites_eq_nil_of_bodyWrites_op instr tail hw
          | branch cond thenB elseB =>
              exact ⟨perfBodyWrites_eq_nil_branch_then cond thenB elseB tail hw,
                perfBodyWrites_eq_nil_branch_else cond thenB elseB tail hw⟩
      | inr htail =>
          exact ih (perfBodyWrites_eq_nil_of_bodyWrites_op_rest
            (match head with
             | .op i => i
             | .branch c t e => by cases head <;> simp_all [perfBodyWrites]) tail (by
                cases head with
                | op i => exact hw
                | branch c t e =>
                    simp only [perfBodyWrites] at hw ⊢
                    exact (List.append_eq_nil_iff.mp hw).2)) htail

end Gabbro.Core.Ast.LowLevel.AccelRuns
