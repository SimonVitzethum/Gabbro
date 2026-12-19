module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB16
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  The ten-event execution of the leak text `r2` over machine B: a
  constant, an allocation, a branch, and a stop, each with tick and
  touch; and its indexed event cases.
-/

/-- The end-of-context event of the leak refuter. -/
def endEvB6 : Ev := .endCtx 0 shp

/-- The events of the leak refuter: constant, allocation and stop,
    each with tick and touch. -/
def evsLeak2 : List Ev :=
  [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, endEvB6, tickEvN,
    touchEvN]

/-- The execution of `r2`. -/
def xLeak2 : Execution := Execution.ofList evsLeak2 (fun _ => 0) none

/-- Every event of the leak list, with its index. -/
theorem evsLeak2_cases {i : Nat} {e : Ev} (h : evsLeak2[i]? = some e) :
    (i = 0 ∧ e = tickEvN) ∨ (i = 1 ∧ e = touchEvN) ∨ (i = 2 ∧ e = allocEv16) ∨
      (i = 3 ∧ e = tickEvN) ∨ (i = 4 ∧ e = touchEvN) ∨ (i = 5 ∧ e = tickEvN) ∨
      (i = 6 ∧ e = touchEvN) ∨ (i = 7 ∧ e = endEvB6) ∨ (i = 8 ∧ e = tickEvN) ∨
      (i = 9 ∧ e = touchEvN) := by
  have hi : i < 10 := (List.getElem_of_getElem? h).1
  interval_cases i <;>
    simp only [evsLeak2, List.getElem?_cons_succ, List.getElem?_cons_zero,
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
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, h.symm⟩)))))))))
end Gabbro.Core.Goal.M1.RefAB3
