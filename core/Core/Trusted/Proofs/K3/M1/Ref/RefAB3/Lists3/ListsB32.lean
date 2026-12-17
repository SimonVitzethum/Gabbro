module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB30
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  The erasure-ordered refuter text and execution over machine B:
  context `0` allocates a cell, spawns context `1` and stores
  through the empty handle; context `1` erases the empty handle.
  The store and the erasure are unordered (the spawn precedes the
  store, so no happens-before path joins them).
-/

/-- The header of the erasure-ordered refuter: context `1` enters at
    line `6`. -/
def rB12D : List DeclLine := [.entry 1 6]

/-- The body of the erasure-ordered refuter: size `512`; allocate;
    one into register `2`; spawn register `2`; store through
    register `1`; erase register `1`. -/
def rB12S : List Stmt := [.const (.num 0) 512, .alloc (.num 1) (.num 0) 0 0 0 false,
  .const (.num 2) 1, .spawn (.num 2) 0, .store (.num 1) (.num 1) (.num 1) .na 0 1 none,
  .erase (.num 1)]

/-- The erasure-ordered refuter text. -/
def rB12 : String := printTextOf rB12D rB12S

theorem rB12_ne : rB12D.length + rB12S.length ≠ 0 := by
  simp only [rB12D, rB12S, List.length_cons, List.length_nil]; omega

theorem rB12_declPrintable : ∀ d ∈ rB12D, DeclPrintable d := by
  intro d hd
  simp only [rB12D, List.mem_singleton] at hd
  subst hd
  exact True.intro

theorem rB12_textOk : ∀ s ∈ rB12S, StmtTextOk s := by
  intro s hs
  have h2 := List.mem_cons.mp hs
  rcases h2 with h | h
  · subst h
    exact stmtTextOk_const
  · have h3 := List.mem_cons.mp h
    rcases h3 with h | h
    · subst h
      exact stmtTextOk_alloc
    · have h4 := List.mem_cons.mp h
      rcases h4 with h | h
      · subst h
        exact stmtTextOk_const
      · have h5 := List.mem_cons.mp h
        rcases h5 with h | h
        · subst h
          exact stmtTextOk_spawn
        · have h6 := List.mem_cons.mp h
          rcases h6 with h | h
          · subst h
            exact stmtTextOk_store
          · have h7 := List.mem_singleton.mp h
            subst h7
            exact stmtTextOk_erase

theorem rB12_decls : DeclsWellFormed rB12 := by
  refine Gabbro.Core.Goal.M1.RefNamed.declsWellFormed_printTextOf
    rB12_declPrintable rB12_textOk rB12_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) ?_ ?_ ?_
    (fun s hs => declareLine_printStmt (rB12_textOk s hs)) <;>
    ((repeat intro) <;> simp_all only [rB12D, rB12S, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false, false_or, exists_false, and_true, true_and,
      and_false, false_and, reduceCtorEq, eq_self_iff_true, or_true, true_or,
      DeclLine.entry.injEq, List.length_cons, List.length_nil] <;>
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

theorem rB12_wellFormed : WellFormedText rB12 := by
  refine Gabbro.Core.Goal.M1.RefNamed.wellFormedText_printTextOf
    rB12_declPrintable rB12_textOk rB12_ne rB12_decls rfl ?_ ?_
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
          rcases h5 with h | h
          · subst h
            rcases hst with h | ⟨r, h⟩ <;> cases h
          · have h6 := List.mem_cons.mp h
            rcases h6 with h | h
            · subst h
              rcases hst with h | ⟨r, h⟩ <;> cases h
            · have h7 := List.mem_singleton.mp h
              subst h7
              rcases hst with h | ⟨r, h⟩ <;> cases h
  · intro c l hl
    simp only [rB12D, List.mem_singleton, DeclLine.entry.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    constructor <;>
      simp only [rB12D, rB12S, List.length_cons, List.length_nil] <;> omega

/-- The store event of the erasure-ordered refuter: a non-atomic
    write of `0` through the allocated handle, citing no answer. -/
def storeEvB12 : Ev :=
  .access ⟨0, 0, true⟩ ⟨0, .write, 0, .na, 0, none, 1, 0, 0⟩ none 1

/-- The erase event of the erasure-ordered refuter: context `1`
    erases the empty handle. -/
def eraseEvB12 : Ev := .erase 1 noHandle

/-- The events of the erasure-ordered refuter: context `0`'s
    constant, allocation, second constant, spawn and store, then
    context `1`'s erase, each with tick and touch. -/
def evsEraseB12 : List Ev :=
  [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, spawnEvB11,
    tickEvN, touchEvN, storeEvB12, tickEvN, touchEvN, eraseEvB12, tickEvB11, touchEvB11]

/-- The execution of `rB12`. -/
def xEraseB12 : Execution := Execution.ofList evsEraseB12 (fun _ => 0) none

/-- Every event of the erasure-ordered list, with its index. -/
theorem evsEraseB12_cases {i : Nat} {e : Ev} (h : evsEraseB12[i]? = some e) :
    (i = 0 ∧ e = tickEvN) ∨ (i = 1 ∧ e = touchEvN) ∨ (i = 2 ∧ e = allocEv16) ∨
      (i = 3 ∧ e = tickEvN) ∨ (i = 4 ∧ e = touchEvN) ∨ (i = 5 ∧ e = tickEvN) ∨
      (i = 6 ∧ e = touchEvN) ∨ (i = 7 ∧ e = spawnEvB11) ∨ (i = 8 ∧ e = tickEvN) ∨
      (i = 9 ∧ e = touchEvN) ∨ (i = 10 ∧ e = storeEvB12) ∨ (i = 11 ∧ e = tickEvN) ∨
      (i = 12 ∧ e = touchEvN) ∨ (i = 13 ∧ e = eraseEvB12) ∨ (i = 14 ∧ e = tickEvB11) ∨
      (i = 15 ∧ e = touchEvB11) := by
  have hi : i < 16 := (List.getElem_of_getElem? h).1
  interval_cases i <;>
    simp only [evsEraseB12, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h <;>
    first
      | exact Or.inl ⟨rfl, h.symm⟩
      | exact Or.inr (Or.inl ⟨rfl, h.symm⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨rfl, h.symm⟩))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))))))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr ⟨rfl, h.symm⟩))))))))))))))

end Gabbro.Core.Goal.M1.RefAB3
