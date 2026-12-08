module

public import Core.Trusted.Axiomatic.Reach
public import Core.Trusted.Axiomatic.OfEvents
public import Core.Trusted.Proofs.Code.ProbRefutable

/-
  The legs of reach and of masked faults are not degenerate: a context whose reach has no channel and that
  sends breaks reach in A and in B, and a set whose only execution has a fault does not mask it.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Declarations in which context `0` has an empty reach. -/
def noReachDecl : Decl := { probDecl [] with reach := fun _ => some ([], []) }

/-- A send of a context with an empty reach breaks reach in A. -/
theorem reachKept_refutable :
    ¬ ReachKept noReachDecl (State.empty fun _ => 0) [.send 0 ⟨0, 0, 0⟩ 0 false none] := by
  intro h
  have h0 := h 0 _ List.getElem?_cons_zero ([], []) rfl
  cases h0

end Gabbro.Core.Ref

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A send of a context with an empty reach breaks reach in B. -/
theorem execution_reachKept_refutable :
    ¬ (Execution.ofList [.send 0 ⟨0, 0, 0⟩ 0 false none] fun _ => 0).ReachKept (fun _ => some ([], []))
      fun _ => false := by
  intro h
  have h0 := h 0 _ List.getElem?_cons_zero ([], []) rfl
  cases h0

/-- The execution whose only event is a fault of the memory. -/
def faultOnly : Execution := Execution.ofList [.fault 0 1] fun _ => 0

/-- Masking can fail: in the set whose only execution has a fault, no fault-free execution exists. -/
theorem faultsMasked_refutable : ¬ FaultsMasked (fun x => x = faultOnly) (fun _ => false) 1 none := by
  intro h
  have hk : faultOnly.FaultsAtMost 1 := by
    refine ⟨[0], Nat.le_refl _, fun i l v hi => ?_⟩
    cases i with
    | zero =>
      change [Ev.fault 0 1][0]? = some _ at hi
      rw [List.getElem?_cons_zero] at hi
      cases hi
      exact List.mem_singleton_self _
    | succ i =>
      change [Ev.fault 0 1][i + 1]? = some _ at hi
      rw [List.getElem?_cons_succ, List.getElem?_nil] at hi
      cases hi
  obtain ⟨y, hy, hnf, _⟩ := h.2 faultOnly rfl hk
  subst hy
  exact hnf 0 0 1 List.getElem?_cons_zero

end Gabbro.Core.Axiomatic
