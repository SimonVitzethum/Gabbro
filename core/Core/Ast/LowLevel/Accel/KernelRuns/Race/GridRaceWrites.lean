module

public import Core.Ast.LowLevel.Accel.KernelRuns.Race.GridRaceNoWrite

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
      constructor
      · intro h
        constructor
        · simp only [perfBodyWrites]
        · simpa [perfBodyWrites] using h
      · intro h
        rcases h with ⟨_, hb⟩
        simpa [perfBodyWrites] using hb
  | cons head tail ih =>
      cases head with
      | op instr =>
          constructor
          · intro h
            have h' : perfOpWrites instr = [] ∧ perfBodyWrites (tail ++ b) = [] := by
              simpa [perfBodyWrites, List.cons_append, List.append_eq_nil_iff] using h
            rcases h' with ⟨hwOp, hrest⟩
            have htailb : perfBodyWrites tail = [] ∧ perfBodyWrites b = [] := ih.mp hrest
            rcases htailb with ⟨hwTail, hwB⟩
            constructor
            · simpa [perfBodyWrites, List.append_eq_nil_iff, hwOp, hwTail]
            · exact hwB
          · intro h
            rcases h with ⟨hwHead, hwB⟩
            have h' : perfOpWrites instr = [] ∧ perfBodyWrites tail = [] := by
              simpa [perfBodyWrites, List.append_eq_nil_iff] using hwHead
            rcases h' with ⟨hwOp, hwTail⟩
            have hrest : perfBodyWrites (tail ++ b) = [] := ih.mpr ⟨hwTail, hwB⟩
            simpa [perfBodyWrites, List.cons_append, List.append_eq_nil_iff, hwOp] using hrest
      | branch cond thenB elseB =>
          constructor
          · intro h
            have h' : perfBodyWrites thenB = [] ∧ perfBodyWrites elseB = [] ∧
                perfBodyWrites (tail ++ b) = [] := by
              simpa [perfBodyWrites, List.cons_append, List.append_eq_nil_iff] using h
            rcases h' with ⟨hwThen, hwElse, hrest⟩
            have htailb : perfBodyWrites tail = [] ∧ perfBodyWrites b = [] := ih.mp hrest
            rcases htailb with ⟨hwTail, hwB⟩
            constructor
            · simpa [perfBodyWrites, List.append_eq_nil_iff, hwThen, hwElse, hwTail]
            · exact hwB
          · intro h
            rcases h with ⟨hwHead, hwB⟩
            have h' : perfBodyWrites thenB = [] ∧ perfBodyWrites elseB = [] ∧
                perfBodyWrites tail = [] := by
              simpa [perfBodyWrites, List.append_eq_nil_iff] using hwHead
            rcases h' with ⟨hwThen, hwElse, hwTail⟩
            have hrest : perfBodyWrites (tail ++ b) = [] := ih.mpr ⟨hwTail, hwB⟩
            simpa [perfBodyWrites, List.cons_append, List.append_eq_nil_iff, hwThen, hwElse]
              using hrest

end Gabbro.Core.Ast.LowLevel.AccelRuns
