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
          simp only [perfBodyWrites, List.cons_append, List.append_eq_nil_iff, ih]
          constructor
          · intro h
            rcases h with ⟨hwOp, hrest⟩
            rcases hrest with ⟨hwTail, hwB⟩
            exact ⟨⟨hwOp, hwTail⟩, hwB⟩
          · intro h
            rcases h with ⟨hwHead, hwB⟩
            rcases hwHead with ⟨hwOp, hwTail⟩
            exact ⟨hwOp, hwTail, hwB⟩
      | branch cond thenB elseB =>
          simp only [perfBodyWrites, List.cons_append, List.append_eq_nil_iff, ih]
          constructor
          · intro h
            rcases h with ⟨hHead, hwB⟩
            rcases hHead with ⟨hThenElse, hwTail⟩
            rcases hThenElse with ⟨hwThen, hwElse⟩
            exact ⟨⟨hwThen, hwElse, hwTail⟩, hwB⟩
          · intro h
            rcases h with ⟨hwHead, hwB⟩
            rcases hwHead with ⟨hwThen, hwElse, hwTail⟩
            exact ⟨⟨hwThen, hwElse⟩, hwTail, hwB⟩

end Gabbro.Core.Ast.LowLevel.AccelRuns
