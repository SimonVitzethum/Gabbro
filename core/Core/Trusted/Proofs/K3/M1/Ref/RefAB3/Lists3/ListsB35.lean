module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists3.ListsB34
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  The erasure refuter text and execution over machine B: a cell is
  allocated at label `1`, the clock is read, its top-labelled value
  is stored through the cell, and the context switches domain
  without erasing.
-/

/-- The body of the erasure refuter: size `512`; allocate at label
    `1`; read the clock into register `2`; store register `2`
    through register `1`; switch to domain `1`. -/
def rB13S : List Stmt := [.const (.num 0) 512, .allocS (.num 1) (.num 3) (.num 0) 1 0 0 false,
  .branch (.num 3) 4, .jump 7, .clock (.num 2), .store (.num 1) (.num 0) (.num 2) .sc 0 1 none,
  .switchDomain 1, .stop]

/-- The erasure refuter text. -/
def rB13 : String := printTextOf [] rB13S

theorem rB13_ne : ([] : List DeclLine).length + rB13S.length ≠ 0 := by
  simp only [rB13S, List.length_cons, List.length_nil]; omega

theorem stmtTextOk_clockB13 : StmtTextOk (.clock (.num 2)) := by
  refine ⟨True.intro, ?_⟩
  intro w hw
  simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact wordOk_clock_word
  · exact wordOk_numWord 2

theorem rB13_textOk : ∀ s ∈ rB13S, StmtTextOk s := by
  intro s hs
  simp only [rB13S, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_allocS
  · exact stmtTextOk_branch
  · exact stmtTextOk_jump
  · exact stmtTextOk_clockB13
  · exact stmtTextOk_store
  · exact stmtTextOk_switchDomain
  · exact stmtTextOk_stop

theorem rB13_wellFormed : WellFormedText rB13 :=
  wellFormed_printNil rB13_textOk rB13_ne (by rfl) (fun t ht => by
    obtain ⟨s, hs, hst⟩ := ht
    simp only [rB13S, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hst with h | ⟨r, h⟩ <;>
      first
        | (cases h <;> left <;>
            simp only [rB13S, List.length_cons, List.length_nil] <;> omega)
        | cases h)


/-- The instruction at a body address of the erasure text. -/
theorem rB13_instrE {i : Nat} {s : Stmt} (hs : rB13S[i]? = some s) :
    (elaborateText rB13).instr i = some (elaborateStmt (namedRegs rB13) s) := by
  have h := elaborateText_printTextOf_instr rB13_textOk rB13_ne hs
  simpa only [rB13, List.length_nil, Nat.zero_add] using h

/-- The branch at address `2` of the erasure text joins at the stop address
    `7`: the taken body runs through the clock, store and switch to the stop,
    and the fall-through jump goes straight to the stop. -/
theorem rB13_joinAt2 : (elaborateText rB13).joinAt 2 = some 7 := by
  have hi2 : (elaborateText rB13).instr 2 = some (.branch 3 4) := by
    have h := rB13_instrE (i := 2) (s := .branch (.num 3) 4)
      (by simp only [rB13S, List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB13, elaborateStmt, elaborateOperand] using h
  have hi3 : (elaborateText rB13).instr 3 = some (.jump 7) := by
    have h := rB13_instrE (i := 3) (s := .jump 7)
      (by simp only [rB13S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB13, elaborateStmt, elaborateOperand] using h
  have hi4 : (elaborateText rB13).instr 4 = some (.clock 2) := by
    have h := rB13_instrE (i := 4) (s := .clock (.num 2))
      (by simp only [rB13S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB13, elaborateStmt, elaborateOperand] using h
  have hi5 : (elaborateText rB13).instr 5 = some (.store 1 0 2 .sc 0 1 none) := by
    have h := rB13_instrE (i := 5) (s := .store (.num 1) (.num 0) (.num 2) .sc 0 1 none)
      (by simp only [rB13S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [rB13, elaborateStmt, elaborateOperand, Option.map_none] using h
  have hi6 : (elaborateText rB13).instr 6 = some (.switchDomain 1) := by
    have h := rB13_instrE (i := 6) (s := .switchDomain 1)
      (by simp only [rB13S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB13, elaborateStmt, elaborateOperand] using h
  have hi7 : (elaborateText rB13).instr 7 = some .stop := by
    have h := rB13_instrE (i := 7) (s := .stop)
      (by simp only [rB13S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [rB13, elaborateStmt, elaborateOperand] using h
  have hr6 : (elaborateText rB13).AllReach 7 6 :=
    Code.AllReach.step (by omega) hi6 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact Code.AllReach.here)
  have hr5 : (elaborateText rB13).AllReach 7 5 :=
    Code.AllReach.step (by omega) hi5 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact hr6)
  have hr4 : (elaborateText rB13).AllReach 7 4 :=
    Code.AllReach.step (by omega) hi4 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact hr5)
  have hr3 : (elaborateText rB13).AllReach 7 3 :=
    Code.AllReach.step (by omega) hi3 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact Code.AllReach.here)
  have hchain : ∀ j, (elaborateText rB13).AllReach j 4 →
      j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
    intro j hj
    rcases allReach_next hj hi4 (List.mem_singleton_self 5) with h | h
    · exact Or.inl h.symm
    · rcases allReach_next h hi5 (List.mem_singleton_self 6) with h | h
      · exact Or.inr (Or.inl h.symm)
      · rcases allReach_next h hi6 (List.mem_singleton_self 7) with h | h
        · exact Or.inr (Or.inr (Or.inl h.symm))
        · cases h with
          | here => exact Or.inr (Or.inr (Or.inr rfl))
          | step _ his hs _ =>
            rw [hi7] at his
            cases his
            exact (hs rfl).elim
  refine code_joinAt_of_isJoin (b := 2) (j := 7) ⟨⟨?_, .branch 3 4, hi2, ?_⟩, ?_⟩
  · omega
  · intro q hq
    simp only [Instr.succs, List.mem_cons, List.mem_singleton] at hq
    rcases hq with rfl | rfl | hq
    · exact hr4
    · exact hr3
    · exact absurd hq List.not_mem_nil
  · intro j' hj'
    obtain ⟨-, i, hi, hall⟩ := hj'
    rw [hi2] at hi
    cases hi
    have h4 := hall 4 List.mem_cons_self
    have h3 := hall 3 (List.mem_cons_of_mem 4 (List.mem_singleton_self 3))
    have hj3 : j' = 3 ∨ j' = 7 := by
      rcases allReach_next h3 hi3 (List.mem_singleton_self 7) with h | h
      · exact Or.inl h.symm
      · cases h with
        | here => exact Or.inr rfl
        | step _ his hs _ =>
          rw [hi7] at his
          cases his
          exact (hs rfl).elim
    rcases hj3 with rfl | rfl
    · have hc := hchain 3 h4
      rcases hc with h | h | h | h <;> omega
    · exact le_refl 7

/-- The clock event of the erasure refuter: value `2`, the two
    ticks before it. -/
def clockEvB13 : Ev := .clockRead 0 3

/-- The store event of the erasure refuter: a sequentially
    consistent write of the clock value `2` at offset `512` (register
    `0`) through the allocated handle, at the top label, duration
    `1`, citing no answer. -/
def storeEvB13 : Ev :=
  .access ⟨0, 0, true⟩ ⟨0, .write, 512, .sc, 3, none, 1, 0, 1 <<< 64⟩ none 1

/-- The switch event of the erasure refuter: switch to domain `1`
    without erasing. -/
def switchEvB13 : Ev := .switchDomain 0 1

/-- The allocation event of the erasure refuter: `512` words at base
    `0`, label `1`. -/
def allocEvB13 : Ev := .alloc 0 0 512 0 0 1 .data 0 1 (fun _ => some (0, 1)) 0

/-- The events of the erasure refuter: constant, allocation, clock,
    store and switch, each with tick and touch. -/
def evsEraseB13 : List Ev :=
  [tickEvN, touchEvN, allocEvB13, tickEvN, touchEvN, tickEvN, touchEvN, clockEvB13, tickEvN,
    touchEvN, storeEvB13, tickEvN, touchEvN, switchEvB13, tickEvN, touchEvN]

/-- The execution of `rB13`. -/
def xEraseB13 : Execution := Execution.ofList evsEraseB13 (fun _ => 0) none

/-- Every event of the erasure list, with its index. -/
theorem evsEraseB13_cases {i : Nat} {e : Ev} (h : evsEraseB13[i]? = some e) :
    (i = 0 ∧ e = tickEvN) ∨ (i = 1 ∧ e = touchEvN) ∨
    (i = 2 ∧ e = allocEvB13) ∨ (i = 3 ∧ e = tickEvN) ∨
    (i = 4 ∧ e = touchEvN) ∨ (i = 5 ∧ e = tickEvN) ∨
    (i = 6 ∧ e = touchEvN) ∨ (i = 7 ∧ e = clockEvB13) ∨
    (i = 8 ∧ e = tickEvN) ∨ (i = 9 ∧ e = touchEvN) ∨
    (i = 10 ∧ e = storeEvB13) ∨ (i = 11 ∧ e = tickEvN) ∨
    (i = 12 ∧ e = touchEvN) ∨ (i = 13 ∧ e = switchEvB13) ∨
    (i = 14 ∧ e = tickEvN) ∨ (i = 15 ∧ e = touchEvN) := by
  have hi : i < 16 := (List.getElem_of_getElem? h).1
  interval_cases i <;>
    simp only [evsEraseB13, List.getElem?_cons_succ, List.getElem?_cons_zero,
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
          Or.inr ( Or.inr ( Or.inr ( Or.inr ( ⟨rfl, h.symm⟩)))))))))))))))
end Gabbro.Core.Goal.M1.RefAB3
