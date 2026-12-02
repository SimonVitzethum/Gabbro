module

public import Core.Ast.LowLevel.Accel.KernelRuns.GridRaceWrites

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

/-- Source invariant: every remaining statement comes from a body with empty
    write footprint. This is stronger than "from the body" and is preserved
    by every grid step because single steps only drop heads/tails and branch
    steps only push tagged sides of existing branch statements. -/
inductive WriteFreeRest : GridRest → Prop where
  | nil : WriteFreeRest []
  | op {instr : PerfCellInstruction} {u : Bool} {tail : GridRest}
      (hw : perfOpWrites instr = [])
      (ht : WriteFreeRest tail) :
      WriteFreeRest ((.op instr, u) :: tail)
  | branch {cond : BranchCondition} {thenB elseB : PerfBody} {u : Bool}
      {tail : GridRest}
      (hthen : perfBodyWrites thenB = [])
      (helse : perfBodyWrites elseB = [])
      (ht : WriteFreeRest tail) :
      WriteFreeRest ((.branch cond thenB elseB, u) :: tail)

theorem writeFreeRest_append {a b : GridRest} :
    WriteFreeRest a → WriteFreeRest b → WriteFreeRest (a ++ b) := by
  intro ha hb
  induction ha with
  | nil => simpa using hb
  | op hw ht ih =>
      exact WriteFreeRest.op hw (ih hb)
  | branch hthen helse ht ih =>
      exact WriteFreeRest.branch hthen helse (ih hb)

theorem writeFreeRest_gridTagRest {b : PerfBody} {u : Bool} :
    perfBodyWrites b = [] → WriteFreeRest (gridTagRest b u) := by
  intro hw
  induction b generalizing u with
  | nil =>
      simp only [gridTagRest]
      exact WriteFreeRest.nil
  | cons head tail ih =>
      cases head with
      | op instr =>
          have hsplit := (perfBodyWrites_append_eq_nil_iff
            ([.op instr]) tail).mp (by simpa [perfBodyWrites] using hw)
          have hwOp : perfOpWrites instr = [] := by
            have h₁ : perfBodyWrites [.op instr] = [] := hsplit.1
            simpa [perfBodyWrites, List.append_nil] using h₁
          have hwTail : perfBodyWrites tail = [] := hsplit.2
          simp only [gridTagRest]
          exact WriteFreeRest.op hwOp (ih hwTail)
      | branch cond thenB elseB =>
          have hwHeadRest : perfBodyWrites (.branch cond thenB elseB :: tail) = [] := by
            simpa using hw
          have hthen : perfBodyWrites thenB = [] :=
            perfBodyWrites_eq_nil_branch_then cond thenB elseB tail hwHeadRest
          have helse : perfBodyWrites elseB = [] :=
            perfBodyWrites_eq_nil_branch_else cond thenB elseB tail hwHeadRest
          have hwTail : perfBodyWrites tail = [] :=
            perfBodyWrites_eq_nil_branch_rest cond thenB elseB tail hwHeadRest
          simp only [gridTagRest]
          exact WriteFreeRest.branch hthen helse (ih hwTail)

theorem writeFreeRest_gridTagBody {body : PerfBody} :
    perfBodyWrites body = [] → WriteFreeRest (gridTagBody body) := by
  intro hw
  induction body with
  | nil =>
      simp only [gridTagBody]
      exact WriteFreeRest.nil
  | cons head tail ih =>
      cases head with
      | op instr =>
          have hwOp : perfOpWrites instr = [] :=
            perfOpWrites_eq_nil_of_bodyWrites_op instr tail hw
          have hwTail : perfBodyWrites tail = [] :=
            perfBodyWrites_eq_nil_of_bodyWrites_op_rest instr tail hw
          simp only [gridTagBody]
          exact WriteFreeRest.op hwOp (ih hwTail)
      | branch cond thenB elseB =>
          have hthen : perfBodyWrites thenB = [] :=
            perfBodyWrites_eq_nil_branch_then cond thenB elseB tail hw
          have helse : perfBodyWrites elseB = [] :=
            perfBodyWrites_eq_nil_branch_else cond thenB elseB tail hw
          have hwTail : perfBodyWrites tail = [] :=
            perfBodyWrites_eq_nil_branch_rest cond thenB elseB tail hw
          simp only [gridTagBody]
          exact WriteFreeRest.branch hthen helse (ih hwTail)

end Gabbro.Core.Ast.LowLevel.AccelRuns
