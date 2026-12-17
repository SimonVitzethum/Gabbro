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
def rB12D : List DeclLine := [.entry 1 8]

/-- The body of the erasure-ordered refuter: size `512`; allocate;
    one into register `2`; spawn register `2`; store through
    register `1`; erase register `1`. -/
def rB12S : List Stmt := [.const (.num 0) 512, .allocS (.num 1) (.num 3) (.num 0) 0 0 0 false,
  .branch (.num 3) 5, .jump 9, .const (.num 2) 1, .spawn (.num 2) 0,
  .store (.num 1) (.num 1) (.num 1) .na 0 1 none, .erase (.num 1), .stop]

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
  simp only [rB12S, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_allocS
  · exact stmtTextOk_branch
  · exact stmtTextOk_jump
  · exact stmtTextOk_const
  · exact stmtTextOk_spawn
  · exact stmtTextOk_store
  · exact stmtTextOk_erase
  · exact stmtTextOk_stop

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
    rB12_declPrintable rB12_textOk rB12_ne rB12_decls (by rfl) ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [rB12S, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hst with h | ⟨r, h⟩ <;>
      first
        | (cases h <;> left <;> constructor <;>
            simp only [rB12D, rB12S, List.length_cons, List.length_nil] <;> omega)
        | cases h
  · intro c l hl
    simp only [rB12D, List.mem_singleton, DeclLine.entry.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    constructor <;>
      simp only [rB12D, rB12S, List.length_cons, List.length_nil] <;> omega


/-- The instruction at a body address of the erasure-ordered text. -/
theorem rB12_instrE {i : Nat} {s : Stmt} (hs : rB12S[i]? = some s) :
    (elaborateText rB12).instr (rB12D.length + i) =
      some (elaborateStmt (namedRegs rB12) s) :=
  elaborateText_printTextOf_instr rB12_textOk rB12_ne hs

/-- The branch at address `3` of the erasure-ordered text joins at the stop
    address `9`: the taken body runs through the spawn, store and erase to the
    stop, and the fall-through jump goes straight to the stop. -/
theorem rB12_joinAt3 : (elaborateText rB12).joinAt 3 = some 9 := by
  have hi3 : (elaborateText rB12).instr 3 = some (.branch 3 5) := by
    have h := rB12_instrE (i := 2) (s := .branch (.num 3) 5)
      (by simp only [rB12S, List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB12, elaborateStmt, elaborateOperand, show rB12D.length + 2 = 3 from rfl] using h
  have hi4 : (elaborateText rB12).instr 4 = some (.jump 9) := by
    have h := rB12_instrE (i := 3) (s := .jump 9)
      (by simp only [rB12S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB12, elaborateStmt, elaborateOperand, show rB12D.length + 3 = 4 from rfl] using h
  have hi5 : (elaborateText rB12).instr 5 = some (.const 2 1) := by
    have h := rB12_instrE (i := 4) (s := .const (.num 2) 1)
      (by simp only [rB12S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB12, elaborateStmt, elaborateOperand, show rB12D.length + 4 = 5 from rfl] using h
  have hi6 : (elaborateText rB12).instr 6 = some (.spawn 2 0) := by
    have h := rB12_instrE (i := 5) (s := .spawn (.num 2) 0)
      (by simp only [rB12S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [rB12, elaborateStmt, elaborateOperand, show rB12D.length + 5 = 6 from rfl] using h
  have hi7 : (elaborateText rB12).instr 7 = some (.store 1 1 1 .na 0 1 none) := by
    have h := rB12_instrE (i := 6) (s := .store (.num 1) (.num 1) (.num 1) .na 0 1 none)
      (by simp only [rB12S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB12, elaborateStmt, elaborateOperand, Option.map_none,
      show rB12D.length + 6 = 7 from rfl] using h
  have hi8 : (elaborateText rB12).instr 8 = some (.erase 1) := by
    have h := rB12_instrE (i := 7) (s := .erase (.num 1))
      (by simp only [rB12S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB12, elaborateStmt, elaborateOperand, show rB12D.length + 7 = 8 from rfl] using h
  have hi9 : (elaborateText rB12).instr 9 = some .stop := by
    have h := rB12_instrE (i := 8) (s := .stop)
      (by simp only [rB12S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [rB12, elaborateStmt, elaborateOperand, show rB12D.length + 8 = 9 from rfl] using h
  have hr8 : (elaborateText rB12).AllReach 9 8 :=
    Code.AllReach.step (by omega) hi8 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact Code.AllReach.here)
  have hr7 : (elaborateText rB12).AllReach 9 7 :=
    Code.AllReach.step (by omega) hi7 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact hr8)
  have hr6 : (elaborateText rB12).AllReach 9 6 :=
    Code.AllReach.step (by omega) hi6 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact hr7)
  have hr5 : (elaborateText rB12).AllReach 9 5 :=
    Code.AllReach.step (by omega) hi5 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact hr6)
  have hr4 : (elaborateText rB12).AllReach 9 4 :=
    Code.AllReach.step (by omega) hi4 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact Code.AllReach.here)
  have hchain : ∀ j, (elaborateText rB12).AllReach j 5 →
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

/-- The store event of the erasure-ordered refuter: a non-atomic
    write of `0` through the allocated handle, citing no answer. -/
def storeEvB12 : Ev :=
  .access ⟨0, 0, true⟩ ⟨0, .write, 0, .na, 0, none, 1, 0, 1 <<< 64⟩ none 1

/-- The erase event of the erasure-ordered refuter: context `1`
    erases the empty handle. -/
def eraseEvB12 : Ev := .erase 1 noHandle

/-- The events of the erasure-ordered refuter: context `0`'s
    constant, allocation, second constant, spawn and store, then
    context `1`'s erase, each with tick and touch. -/
def evsEraseB12 : List Ev :=
  [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, tickEvN, touchEvN,
    spawnEvB11, tickEvN, touchEvN, storeEvB12, tickEvN, touchEvN, eraseEvB12, tickEvB11,
    touchEvB11]

/-- The execution of `rB12`. -/
def xEraseB12 : Execution := Execution.ofList evsEraseB12 (fun _ => 0) none

/-- Every event of the erasure-ordered list, with its index. -/
theorem evsEraseB12_cases {i : Nat} {e : Ev} (h : evsEraseB12[i]? = some e) :
    (i = 0 ∧ e = tickEvN) ∨ (i = 1 ∧ e = touchEvN) ∨
    (i = 2 ∧ e = allocEv16) ∨ (i = 3 ∧ e = tickEvN) ∨
    (i = 4 ∧ e = touchEvN) ∨ (i = 5 ∧ e = tickEvN) ∨
    (i = 6 ∧ e = touchEvN) ∨ (i = 7 ∧ e = tickEvN) ∨
    (i = 8 ∧ e = touchEvN) ∨ (i = 9 ∧ e = spawnEvB11) ∨
    (i = 10 ∧ e = tickEvN) ∨ (i = 11 ∧ e = touchEvN) ∨
    (i = 12 ∧ e = storeEvB12) ∨ (i = 13 ∧ e = tickEvN) ∨
    (i = 14 ∧ e = touchEvN) ∨ (i = 15 ∧ e = eraseEvB12) ∨
    (i = 16 ∧ e = tickEvB11) ∨ (i = 17 ∧ e = touchEvB11) := by
  have hi : i < 18 := (List.getElem_of_getElem? h).1
  interval_cases i <;>
    simp only [evsEraseB12, List.getElem?_cons_succ, List.getElem?_cons_zero,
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
