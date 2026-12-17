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
def rB14D : List DeclLine := [.entry 1 8]

/-- The body of the race refuter: size `512`; allocate;
    one into register `2`; spawn register `2`; store through
    register `1`; store through register `1` again. -/
def rB14S : List Stmt := [.const (.num 0) 512, .allocS (.num 1) (.num 3) (.num 0) 0 0 0 false,
  .branch (.num 3) 5, .jump 9, .const (.num 2) 1, .spawn (.num 2) 0,
  .store (.num 1) (.num 1) (.num 1) .na 0 1 none, .store (.num 1) (.num 1) (.num 1) .na 0 1 none,
  .stop]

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
  simp only [rB14S, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_allocS
  · exact stmtTextOk_branch
  · exact stmtTextOk_jump
  · exact stmtTextOk_const
  · exact stmtTextOk_spawn
  · exact stmtTextOk_store
  · exact stmtTextOk_store
  · exact stmtTextOk_stop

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
    rB14_declPrintable rB14_textOk rB14_ne rB14_decls (by rfl) ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [rB14S, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hst with h | ⟨r, h⟩ <;>
      first
        | (cases h <;> left <;> constructor <;>
            simp only [rB14D, rB14S, List.length_cons, List.length_nil] <;> omega)
        | cases h
  · intro c l hl
    simp only [rB14D, List.mem_singleton, DeclLine.entry.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    constructor <;>
      simp only [rB14D, rB14S, List.length_cons, List.length_nil] <;> omega


/-- The instruction at a body address of the race text. -/
theorem rB14_instrE {i : Nat} {s : Stmt} (hs : rB14S[i]? = some s) :
    (elaborateText rB14).instr (rB14D.length + i) =
      some (elaborateStmt (namedRegs rB14) s) :=
  elaborateText_printTextOf_instr rB14_textOk rB14_ne hs

/-- The branch at address `3` of the race text joins at the stop address `9`:
    the taken body runs through the spawn and both stores to the stop, and the
    fall-through jump goes straight to the stop. -/
theorem rB14_joinAt3 : (elaborateText rB14).joinAt 3 = some 9 := by
  have hi3 : (elaborateText rB14).instr 3 = some (.branch 3 5) := by
    have h := rB14_instrE (i := 2) (s := .branch (.num 3) 5)
      (by simp only [rB14S, List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB14, elaborateStmt, elaborateOperand, show rB14D.length + 2 = 3 from rfl] using h
  have hi4 : (elaborateText rB14).instr 4 = some (.jump 9) := by
    have h := rB14_instrE (i := 3) (s := .jump 9)
      (by simp only [rB14S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB14, elaborateStmt, elaborateOperand, show rB14D.length + 3 = 4 from rfl] using h
  have hi5 : (elaborateText rB14).instr 5 = some (.const 2 1) := by
    have h := rB14_instrE (i := 4) (s := .const (.num 2) 1)
      (by simp only [rB14S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB14, elaborateStmt, elaborateOperand, show rB14D.length + 4 = 5 from rfl] using h
  have hi6 : (elaborateText rB14).instr 6 = some (.spawn 2 0) := by
    have h := rB14_instrE (i := 5) (s := .spawn (.num 2) 0)
      (by simp only [rB14S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [rB14, elaborateStmt, elaborateOperand, show rB14D.length + 5 = 6 from rfl] using h
  have hi7 : (elaborateText rB14).instr 7 = some (.store 1 1 1 .na 0 1 none) := by
    have h := rB14_instrE (i := 6) (s := .store (.num 1) (.num 1) (.num 1) .na 0 1 none)
      (by simp only [rB14S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB14, elaborateStmt, elaborateOperand, Option.map_none,
      show rB14D.length + 6 = 7 from rfl] using h
  have hi8 : (elaborateText rB14).instr 8 = some (.store 1 1 1 .na 0 1 none) := by
    have h := rB14_instrE (i := 7) (s := .store (.num 1) (.num 1) (.num 1) .na 0 1 none)
      (by simp only [rB14S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB14, elaborateStmt, elaborateOperand, Option.map_none,
      show rB14D.length + 7 = 8 from rfl] using h
  have hi9 : (elaborateText rB14).instr 9 = some .stop := by
    have h := rB14_instrE (i := 8) (s := .stop)
      (by simp only [rB14S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [rB14, elaborateStmt, elaborateOperand, show rB14D.length + 8 = 9 from rfl] using h
  have hr8 : (elaborateText rB14).AllReach 9 8 :=
    Code.AllReach.step (by omega) hi8 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact Code.AllReach.here)
  have hr7 : (elaborateText rB14).AllReach 9 7 :=
    Code.AllReach.step (by omega) hi7 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact hr8)
  have hr6 : (elaborateText rB14).AllReach 9 6 :=
    Code.AllReach.step (by omega) hi6 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact hr7)
  have hr5 : (elaborateText rB14).AllReach 9 5 :=
    Code.AllReach.step (by omega) hi5 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact hr6)
  have hr4 : (elaborateText rB14).AllReach 9 4 :=
    Code.AllReach.step (by omega) hi4 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact Code.AllReach.here)
  have hchain : ∀ j, (elaborateText rB14).AllReach j 5 →
      j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by
    intro j hj
    rcases allReach_next hj hi5 (List.mem_singleton_self 6) with h | h
    · exact Or.inl h.symm
    · rcases allReach_next h hi6 (List.mem_singleton_self 7) with h | h
      · exact Or.inr (Or.inl h.symm)
      · rcases allReach_next h hi7 (List.mem_singleton_self 8) with h | h
        · exact Or.inr (Or.inr (Or.inl h.symm))
        · rcases allReach_next h hi8 (List.mem_singleton_self 9) with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
          · cases h with
            | here => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
            | step _ his hs _ =>
              rw [hi9] at his
              cases his
              exact (hs rfl).elim
  refine code_joinAt_of_isJoin (b := 3) (j := 9) ⟨⟨?_, .branch 3 5, hi3, ?_⟩, ?_⟩
  · omega
  · intro q hq
    simp only [Instr.succs, List.mem_cons, List.mem_singleton] at hq
    rcases hq with rfl | rfl | hq
    · exact hr5
    · exact hr4
    · exact absurd hq List.not_mem_nil
  · intro j' hj'
    obtain ⟨-, i, hi, hall⟩ := hj'
    rw [hi3] at hi
    cases hi
    have h5 := hall 5 List.mem_cons_self
    have h4 := hall 4 (List.mem_cons_of_mem 5 (List.mem_singleton_self 4))
    have hj4 : j' = 4 ∨ j' = 9 := by
      rcases allReach_next h4 hi4 (List.mem_singleton_self 9) with h | h
      · exact Or.inl h.symm
      · cases h with
        | here => exact Or.inr rfl
        | step _ his hs _ =>
          rw [hi9] at his
          cases his
          exact (hs rfl).elim
    rcases hj4 with rfl | rfl
    · have hc := hchain 4 h5
      rcases hc with h | h | h | h | h <;> omega
    · exact le_refl 9

/-- The store event of the race refuter: a non-atomic
    write of `0` through the allocated handle, citing no answer. -/
def storeEvB14C0 : Ev :=
  .access ⟨0, 0, true⟩ ⟨0, .write, 0, .na, 0, none, 1, 0, 1 <<< 64⟩ none 1

/-- The second store event of the race refuter: context `1` writes
    the same word through the empty handle, citing no answer. -/
def storeEvB14 : Ev :=
  .access noHandle ⟨1, .write, 0, .na, 0, none, 1, 0, 0⟩ none 1

/-- The events of the race refuter: context `0`'s
    constant, allocation, second constant, spawn and store, then
    context `1`'s store, each with tick and touch. -/
def evsRaceB14 : List Ev :=
  [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
    spawnEvB11, tickEvN, touchEvN, storeEvB14C0, tickEvN, touchEvN, storeEvB14, tickEvB11,
    touchEvB11]

/-- The execution of `rB14`. -/
def xRaceB14 : Execution := Execution.ofList evsRaceB14 (fun _ => 0) none

/-- Every event of the erasure-ordered list, with its index. -/
theorem evsRaceB14_cases {i : Nat} {e : Ev} (h : evsRaceB14[i]? = some e) :
    (i = 0 ∧ e = tickEvN) ∨ (i = 1 ∧ e = touchEvN) ∨
    (i = 2 ∧ e = allocEv16) ∨ (i = 3 ∧ e = tickEvN) ∨
    (i = 4 ∧ e = touchEvN) ∨ (i = 5 ∧ e = tickEvN) ∨
    (i = 6 ∧ e = touchEvN) ∨ (i = 7 ∧ e = tickEvN) ∨
    (i = 8 ∧ e = touchEvN) ∨ (i = 9 ∧ e = spawnEvB11) ∨
    (i = 10 ∧ e = tickEvN) ∨ (i = 11 ∧ e = touchEvN) ∨
    (i = 12 ∧ e = storeEvB14C0) ∨ (i = 13 ∧ e = tickEvN) ∨
    (i = 14 ∧ e = touchEvN) ∨ (i = 15 ∧ e = storeEvB14) ∨
    (i = 16 ∧ e = tickEvB11) ∨ (i = 17 ∧ e = touchEvB11) := by
  have hi : i < 18 := (List.getElem_of_getElem? h).1
  interval_cases i <;>
    simp only [evsRaceB14, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h <;>
    first
      | exact Or.inl ⟨rfl, h.symm⟩
      | exact Or.inr ( Or.inl ⟨rfl, h.symm⟩)
      | exact Or.inr ( Or.inr ( Or.inl ⟨rfl, h.symm⟩))
      | exact Or.inr ( Or.inr ( Or.inr ( Or.inl ⟨rfl, h.symm⟩)))
      | exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inl ⟨rfl, h.symm⟩))))
      | exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inl ⟨rfl, h.symm⟩)))))
      | exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inl ⟨rfl, h.symm⟩))))))
      | exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inl ⟨rfl, h.symm⟩)))))))
      | exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inl ⟨rfl, h.symm⟩))))))
          ))
      | exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
          Or.inl ⟨rfl, h.symm⟩)))))))))
      | exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
          Or.inl ⟨rfl, h.symm⟩))))))))))
      | exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
          Or.inl ⟨rfl, h.symm⟩)))))))))))
      | exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
          Or.inr ( Or.inl ⟨rfl, h.symm⟩))))))))))))
      | exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
          Or.inr ( Or.inr ( Or.inl ⟨rfl, h.symm⟩)))))))))))))
      | exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
          Or.inr ( Or.inr ( Or.inr ( Or.inl ⟨rfl, h.symm⟩))))))))))))))
      | exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
          Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inl ⟨rfl, h.symm⟩)))))))))))))))
      | exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
          Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inl ⟨rfl, h.symm⟩))))))))))))))))
      | exact Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
          Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( ⟨rfl, h.symm⟩)))))))))))))))))
end Gabbro.Core.Goal.M1.RefAB3
