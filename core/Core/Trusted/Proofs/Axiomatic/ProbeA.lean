module

public import Core.Trusted.Axiomatic.NonVacuous

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

example (x : Execution) (d : Nat) (budget : Nat → Option Nat) :
    (GuaranteeList x d budget)[2]! = Temporal x := rfl

example (x : Execution) (d : Nat) (budget : Nat → Option Nat) :
    (GuaranteeList x d budget)[0]! = x.WellFormed := rfl

example (x : Execution) (d : Nat) (budget : Nat → Option Nat) :
    (GuaranteeList x d budget)[21]! = BudgetsMet x budget := rfl

example (x : Execution) (d : Nat) (budget : Nat → Option Nat)
    (h : (GuaranteeList x d budget)[2]!) : Temporal x := h

def probeRun : Execution :=
  Execution.ofList [Ev.erase 0 ⟨7, 3, true, 0⟩] (fun _ => 0) (fun _ => [])

example : probeRun.event 0 = some (Ev.erase 0 ⟨7, 3, true, 0⟩) := rfl

example (i : Nat) (h : probeRun.event i = some (Ev.erase 0 ⟨7, 3, true, 0⟩)) : i < 1 := by
  have he : ([Ev.erase 0 ⟨7, 3, true, 0⟩ : List Ev][i]? = some _) := h
  exact (List.getElem_of_getElem? he).1

example (j : Nat) (hj : j < guaranteeCount) (hne : j ≠ 2) :
    j = 0 ∨ j = 1 ∨ j = 3 := by
  have hj22 : j < 22 := hj
  omega

example {x : Execution} (hpo : ∀ i j, x.po i j → i < j)
    (hsw : ∀ i j, Sw x i j → i < j) {i j : Nat} (h : Hb x i j) : i < j := by
  induction h with
  | po h => exact hpo _ _ h
  | sw h => exact hsw _ _ h
  | trans _ _ ih1 ih2 => omega

example : ¬ Nat.land 1 0 = 1 := by decide

example (h : (Ev.alloc 0 0 10 0 0 0 CellKind.data 0 0).Uses 0 ⟨0, 0, true, 0⟩) :
    False := by
  cases h

example (h : (none : Option Nat) = some 3) : False := by
  cases h

end Gabbro.Core.Axiomatic
