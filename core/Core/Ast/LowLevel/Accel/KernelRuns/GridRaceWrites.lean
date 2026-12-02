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
          constructor
          · intro h
            have h' : perfOpWrites instr = [] ∧ perfBodyWrites (tail ++ b) = [] := by
              simpa [perfBodyWrites, List.cons_append, List.append_eq_nil_iff] using h
            rcases h' with ⟨hwOp, hrest⟩
            have htailb := ih.mp hrest
            exact ⟨⟨hwOp, htailb.1⟩, htailb.2⟩
          · intro h
            rcases h with ⟨hwHead, hwB⟩
            rcases hwHead with ⟨hwOp, hwTail⟩
            have hrest : perfBodyWrites (tail ++ b) = [] := ih.mpr ⟨hwTail, hwB⟩
            simpa [perfBodyWrites, List.cons_append, List.append_eq_nil_iff, hwOp] using hrest
      | branch cond thenB elseB =>
          constructor
          · intro h
            have h' :
                (perfBodyWrites thenB = [] ∧ perfBodyWrites elseB = []) ∧
                  perfBodyWrites (tail ++ b) = [] := by
              simpa [perfBodyWrites, List.cons_append, List.append_eq_nil_iff] using h
            rcases h' with ⟨hThenElse, hrest⟩
            rcases hThenElse with ⟨hwThen, hwElse⟩
            have htailb := ih.mp hrest
            exact ⟨⟨hwThen, hwElse, htailb.1⟩, htailb.2⟩
          · intro h
            rcases h with ⟨hwHead, hwB⟩
            rcases hwHead with ⟨hwThen, hwElse, hwTail⟩
            have hrest : perfBodyWrites (tail ++ b) = [] := ih.mpr ⟨hwTail, hwB⟩
            simpa [perfBodyWrites, List.cons_append, List.append_eq_nil_iff, hwThen, hwElse]
              using hrest

end Gabbro.Core.Ast.LowLevel.AccelRuns
