module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists3.ListsB39
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  The race refuter text and execution over machine B: context `0`
  allocates a cell, spawns context `1` and stores through the
  allocated handle; context `1` stores the same word through the
  empty handle. The two stores are unordered (the spawn precedes
  the first store, so no happens-before path joins them).
-/

/-- The header of the race refuter: context `1` enters at
    line `6`. -/
def rB14D : List DeclLine := [.entry 1 6]

/-- The body of the race refuter: size `512`; allocate;
    one into register `2`; spawn register `2`; store through
    register `1`; store through register `1` again. -/
def rB14S : List Stmt := [.const (.num 0) 512, .alloc (.num 1) (.num 0) 0 0 0 false,
  .const (.num 2) 1, .spawn (.num 2) 0, .store (.num 1) (.num 1) (.num 1) .na 0 1 none,
  .store (.num 1) (.num 1) (.num 1) .na 0 1 none]

/-- The race refuter text. -/
def rB14 : String := printTextOf rB14D rB14S

theorem rB14_ne : rB14D.length + rB14S.length ≠ 0 := by
  simp only [rB14D, rB14S, List.length_cons, List.length_nil]; omega

theorem rB14_declPrintable : ∀ d ∈ rB14D, DeclPrintable d := by
  intro d hd
  simp only [rB14D, List.mem_singleton] at hd
  subst hd
  exact True.intro

theorem rB14_textOk : ∀ s ∈ rB14S, StmtTextOk s := by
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
            exact stmtTextOk_store

theorem rB14_decls : DeclsWellFormed rB14 := by
  refine Gabbro.Core.Goal.M1.RefNamed.declsWellFormed_printTextOf
    rB14_declPrintable rB14_textOk rB14_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) ?_ ?_ ?_
    (fun s hs => declareLine_printStmt (rB14_textOk s hs)) <;>
    ((repeat intro) <;> simp_all only [rB14D, rB14S, List.mem_cons, List.mem_singleton,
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

theorem rB14_wellFormed : WellFormedText rB14 := by
  refine Gabbro.Core.Goal.M1.RefNamed.wellFormedText_printTextOf
    rB14_declPrintable rB14_textOk rB14_ne rB14_decls rfl ?_ ?_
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
    simp only [rB14D, List.mem_singleton, DeclLine.entry.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    constructor <;>
      simp only [rB14D, rB14S, List.length_cons, List.length_nil] <;> omega

/-- The store event of the race refuter: a non-atomic
    write of `0` through the allocated handle, citing no answer. -/
def storeEvB14C0 : Ev :=
  .access ⟨0, 0, true⟩ ⟨0, .write, 0, .na, 0, none, 1, 0, 0⟩ none 1

/-- The second store event of the race refuter: context `1` writes
    the same word through the empty handle, citing no answer. -/
def storeEvB14 : Ev :=
  .access noHandle ⟨1, .write, 0, .na, 0, none, 1, 0, 0⟩ none 1

/-- The events of the race refuter: context `0`'s
    constant, allocation, second constant, spawn and store, then
    context `1`'s store, each with tick and touch. -/
def evsRaceB14 : List Ev :=
  [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, spawnEvB11,
    tickEvN, touchEvN, storeEvB14C0, tickEvN, touchEvN, storeEvB14, tickEvB11, touchEvB11]

/-- The execution of `rB14`. -/
def xRaceB14 : Execution := Execution.ofList evsRaceB14 (fun _ => 0) none

/-- Every event of the erasure-ordered list, with its index. -/
theorem evsRaceB14_cases {i : Nat} {e : Ev} (h : evsRaceB14[i]? = some e) :
    (i = 0 ∧ e = tickEvN) ∨ (i = 1 ∧ e = touchEvN) ∨ (i = 2 ∧ e = allocEv16) ∨
      (i = 3 ∧ e = tickEvN) ∨ (i = 4 ∧ e = touchEvN) ∨ (i = 5 ∧ e = tickEvN) ∨
      (i = 6 ∧ e = touchEvN) ∨ (i = 7 ∧ e = spawnEvB11) ∨ (i = 8 ∧ e = tickEvN) ∨
      (i = 9 ∧ e = touchEvN) ∨ (i = 10 ∧ e = storeEvB14C0) ∨ (i = 11 ∧ e = tickEvN) ∨
      (i = 12 ∧ e = touchEvN) ∨ (i = 13 ∧ e = storeEvB14) ∨ (i = 14 ∧ e = tickEvB11) ∨
      (i = 15 ∧ e = touchEvB11) := by
  have hi : i < 16 := (List.getElem_of_getElem? h).1
  interval_cases i <;>
    simp only [evsRaceB14, List.getElem?_cons_succ, List.getElem?_cons_zero,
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
