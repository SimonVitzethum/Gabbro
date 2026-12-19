module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.ListsA12
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefNamed

/-!
  The stored-label refuter over machine A (NV:228 index 24): an answer of label
  `1` (declared by the `label` line) taken into a register and stored through the
  empty handle into a cell of label `0`.
-/

/-- The header of the stored-label refuter: answers to question `0` carry label
    `1`. -/
def r24D : List DeclLine := [.label 0 1]

/-- Its body: ask `0`, take the answer, read its payload, store it. -/
def r24S : List Stmt := [.ask (.num 0), .take (.num 1) (.num 0), .msgPayload (.num 2) (.num 1),
  .store (.num 0) (.num 0) (.num 2) .sc 0 1 none, .stop]

/-- The stored-label refuter text. -/
def r24 : String := printTextOf r24D r24S

theorem r24_ne : r24D.length + r24S.length ≠ 0 := by
  simp only [r24D, r24S, List.length_cons, List.length_nil]; omega

theorem r24_declPrintable : ∀ d ∈ r24D, DeclPrintable d := by
  intro d hd
  simp only [r24D, List.mem_singleton] at hd
  subst hd
  exact True.intro

theorem r24_textOk : ∀ s ∈ r24S, StmtTextOk s := by
  intro s hs
  have h2 := List.mem_cons.mp hs
  rcases h2 with h | h
  · subst h
    exact stmtTextOk_ask
  · have h3 := List.mem_cons.mp h
    rcases h3 with h | h
    · subst h
      exact stmtTextOk_take
    · have h4 := List.mem_cons.mp h
      rcases h4 with h | h
      · subst h
        exact stmtTextOk_msgPayload
      · have h5 := List.mem_cons.mp h
        rcases h5 with rfl | h5
        · exact stmtTextOk_store
        · have hStop := List.mem_singleton.mp h5
          subst hStop
          exact stmtTextOk_stop

theorem r24_decls : DeclsWellFormed r24 := by
  refine declsWellFormed_printTextOf r24_declPrintable r24_textOk r24_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) ?_ ?_ ?_
    (fun s hs => declareLine_printStmt (r24_textOk s hs)) <;>
    ((repeat intro) <;> simp_all only [r24D, r24S, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false, false_or, exists_false, and_true, true_and, and_false, false_and,
      reduceCtorEq, eq_self_iff_true, DeclLine.label.injEq] <;>
      first | omega | exact Iff.rfl | (simp only [domain_eq_nat]; omega) |
        exact ⟨lt_of_lt_of_le (by omega) pow64_ge_512,
          lt_of_lt_of_le (by omega) pow64_ge_512⟩ |
        (refine ⟨?_, ?_⟩ <;> (repeat intro) <;>
          first | omega | (subst_vars; simp only [domain_eq_nat, ctx_eq_nat]; omega) |
          (simp only [domain_eq_nat, ctx_eq_nat]; omega)) |
        exact ⟨lt_of_lt_of_le (by omega) pow64_ge_512,
          lt_of_lt_of_le (by omega) pow64_ge_512,
          by have h512 := pow64_ge_512; omega⟩ |
        (have h512 := pow64_ge_512; omega))

theorem r24_wellFormed : WellFormedText r24 := by
  refine wellFormedText_printTextOf r24_declPrintable r24_textOk r24_ne r24_decls (by rfl) ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    have h2 := List.mem_cons.mp hs
    rcases h2 with h | h
    · subst h
      rcases hst with h | ⟨r, h⟩ <;> cases h
    · have h3 := List.mem_cons.mp h
      rcases h3 with h | h
      · subst h
        rcases hst with h | ⟨r, h⟩ <;> cases h
      · have h4 := List.mem_cons.mp h
        rcases h4 with h | h
        · subst h
          rcases hst with h | ⟨r, h⟩ <;> cases h
        · have h5 := List.mem_cons.mp h
          rcases h5 with rfl | h5
          · rcases hst with h | ⟨r, h⟩ <;> cases h
          · have hStop := List.mem_singleton.mp h5
            subst hStop
            rcases hst with h | ⟨r, h⟩ <;> cases h
  · intro c l hl
    simp only [r24D, List.mem_singleton, List.not_mem_nil, or_false] at hl
    exact absurd hl (by simp only [reduceCtorEq, not_false_eq_true])

end Gabbro.Core.Goal.M1.RefAB
