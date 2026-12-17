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
def rB13S : List Stmt := [.const (.num 0) 512, .alloc (.num 1) (.num 0) 1 0 0 false,
  .clock (.num 2), .store (.num 1) (.num 0) (.num 2) .sc 0 1 none, .switchDomain 1]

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
        exact stmtTextOk_clockB13
      · have h5 := List.mem_cons.mp h
        rcases h5 with h | h
        · subst h
          exact stmtTextOk_store
        · have h6 := List.mem_singleton.mp h
          subst h6
          exact stmtTextOk_switchDomain

theorem rB13_wellFormed : WellFormedText rB13 :=
  wellFormed_printNil rB13_textOk rB13_ne (by rfl) (fun t ht => by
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
          · have h6 := List.mem_singleton.mp h
            subst h6
            rcases hst with h | ⟨r, h⟩ <;> cases h)

/-- The clock event of the erasure refuter: value `2`, the two
    ticks before it. -/
def clockEvB13 : Ev := .clockRead 0 2

/-- The store event of the erasure refuter: a sequentially
    consistent write of the clock value `2` at offset `512` (register
    `0`) through the allocated handle, at the top label, duration
    `1`, citing no answer. -/
def storeEvB13 : Ev :=
  .access ⟨0, 0, true⟩ ⟨0, .write, 512, .sc, 2, none, 1, 0, 1 <<< 64⟩ none 1

/-- The switch event of the erasure refuter: switch to domain `1`
    without erasing. -/
def switchEvB13 : Ev := .switchDomain 0 1

/-- The allocation event of the erasure refuter: `512` words at base
    `0`, label `1`. -/
def allocEvB13 : Ev := .alloc 0 0 512 0 0 1 .data 0 1 (fun _ => some (0, 1))

/-- The events of the erasure refuter: constant, allocation, clock,
    store and switch, each with tick and touch. -/
def evsEraseB13 : List Ev :=
  [tickEvN, touchEvN, allocEvB13, tickEvN, touchEvN, clockEvB13, tickEvN, touchEvN,
    storeEvB13, tickEvN, touchEvN, switchEvB13, tickEvN, touchEvN]

/-- The execution of `rB13`. -/
def xEraseB13 : Execution := Execution.ofList evsEraseB13 (fun _ => 0) none

/-- Every event of the erasure list, with its index. -/
theorem evsEraseB13_cases {i : Nat} {e : Ev} (h : evsEraseB13[i]? = some e) :
    (i = 0 ∧ e = tickEvN) ∨ (i = 1 ∧ e = touchEvN) ∨ (i = 2 ∧ e = allocEvB13) ∨
      (i = 3 ∧ e = tickEvN) ∨ (i = 4 ∧ e = touchEvN) ∨ (i = 5 ∧ e = clockEvB13) ∨
      (i = 6 ∧ e = tickEvN) ∨ (i = 7 ∧ e = touchEvN) ∨ (i = 8 ∧ e = storeEvB13) ∨
      (i = 9 ∧ e = tickEvN) ∨ (i = 10 ∧ e = touchEvN) ∨ (i = 11 ∧ e = switchEvB13) ∨
      (i = 12 ∧ e = tickEvN) ∨ (i = 13 ∧ e = touchEvN) := by
  have hi : i < 14 := (List.getElem_of_getElem? h).1
  interval_cases i <;>
    simp only [evsEraseB13, List.getElem?_cons_succ, List.getElem?_cons_zero,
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
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, h.symm⟩)))))))))))))

end Gabbro.Core.Goal.M1.RefAB3
