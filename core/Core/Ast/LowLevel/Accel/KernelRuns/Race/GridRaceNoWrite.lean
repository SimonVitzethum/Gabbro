module

public import Core.Ast.LowLevel.Accel.KernelRuns.Race.GridRaceSource

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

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
          cases head with
          | op instr =>
              exact ih (perfBodyWrites_eq_nil_of_bodyWrites_op_rest instr tail hw) htail
          | branch cond thenB elseB =>
              exact ih (perfBodyWrites_eq_nil_branch_rest cond thenB elseB tail hw) htail

end Gabbro.Core.Ast.LowLevel.AccelRuns
