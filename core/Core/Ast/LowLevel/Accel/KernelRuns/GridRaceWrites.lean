module

public import Core.Ast.LowLevel.Accel.KernelRuns.GridRaceNoWrite

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog

theorem perfBodyWrites_append_eq_nil_iff (a b : PerfBody) :
    perfBodyWrites (a ++ b) = [] ↔ perfBodyWrites a = [] ∧ perfBodyWrites b = [] := by
  induction a with
  | nil =>
      simp only [perfBodyWrites, List.nil_append, true_and]
  | cons head tail ih =>
      cases head with
      | op instr =>
          simp only [perfBodyWrites, List.append_assoc, List.append_eq_nil_iff, ih]
          constructor
          · intro h
            exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
          · intro h
            exact ⟨h.1.1, h.1.2, h.2⟩
      | branch cond thenB elseB =>
          simp only [perfBodyWrites, List.append_assoc, List.append_eq_nil_iff, ih]
          constructor
          · intro h
            refine ⟨⟨h.1.1.1, h.1.1.2, h.1.2⟩, h.2⟩
          · intro h
            refine ⟨⟨h.1.1, h.1.2.1, h.1.2.2⟩, h.2⟩

theorem perfBodyWrites_gridTagBody_eq_nil {body : PerfBody} :
    perfBodyWrites body = [] → perfBodyWrites (gridUntag (gridTagBody body)) = [] := by
  intro h
  rw [gridUntag_tag]
  exact h

theorem perfBodyWrites_gridTagRest_eq_nil {b : PerfBody} {u : Bool} :
    perfBodyWrites b = [] → perfBodyWrites (gridUntag (gridTagRest b u)) = [] := by
  intro h
  rw [gridUntag_tagRest]
  exact h

end Gabbro.Core.Ast.LowLevel.AccelRuns
