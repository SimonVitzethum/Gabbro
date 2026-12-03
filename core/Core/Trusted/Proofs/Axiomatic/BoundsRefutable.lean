module

public import Core.Trusted.Axiomatic.Bounds
public import Core.Trusted.Axiomatic.OfEvents
public import Core.Trusted.Proofs.Axiomatic.Required

/-
  The memory limit of machine B is not decoration: one live cell of one word in a domain whose limit is
  zero violates it.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A run that creates one cell of one word and then fences. -/
def xMem : Execution :=
  Execution.ofList [.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => none), .fence 0 .na] (fun _ => 0)

/-- Nothing ends a cell in the run. -/
theorem xMem_noEnds (f : Nat) : ¬ xMem.Ends f 0 0 := by
  intro hf
  rcases hf with ⟨c, h, d, he, _⟩ | ⟨c, h, he, _⟩ | ⟨c, h, he, _⟩ <;>
  · have hm := List.mem_of_getElem? he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 <;> cases h1

/-- The cell is alive at the fence. -/
theorem xMem_live : xMem.LiveAt 1 0 0 :=
  ⟨0, 1, 0, 0, .data, 0, ⟨0, 0, _, rfl⟩, Hb.po ⟨Nat.zero_lt_one, _, _, rfl, rfl, rfl⟩,
    fun f hf => (xMem_noEnds f hf).elim⟩

/-- B's memory limit can be violated. -/
theorem memoryWithin_refutable : ∃ x limit, ¬ MemoryWithin x limit := by
  refine ⟨xMem, fun _ => some 0, fun h => ?_⟩
  have hw := h 1 0 0 rfl [0] (List.pairwise_singleton _ 0) (by
    intro a ha
    rw [List.mem_singleton] at ha
    subst ha
    exact ⟨0, 0, 1, 0, 0, .data, 0, 0, _, rfl, xMem_live⟩)
  have h1 : xMem.allocSize 0 = 1 := rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1] at hw
  omega

/-- A run that writes data of label one into a cell of label zero. -/
def xStoreUp : Execution :=
  Execution.ofList [.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => none), .access ⟨0, 0, true, 0⟩ ⟨0, .write, 0, .na, 5, none, 1, 0, 1⟩ none 0]
    (fun _ => 0)

/-- B's label of stored data can be violated. -/
theorem storesWithinLabel_refutable : ∃ x, ¬ StoresWithinLabel x := by
  refine ⟨xStoreUp, fun h => ?_⟩
  have hl := h 1 ⟨0, 0, true, 0⟩ ⟨0, .write, 0, .na, 5, none, 1, 0, 1⟩ none 0 rfl rfl 0
    (Or.inl ⟨0, 1, 0, .data, 0, ⟨0, 0, _, rfl⟩⟩)
  exact absurd hl (Nat.not_succ_le_zero 0)

/-- A run that grants a cell of label one to context 1. -/
def xGrantUp : Execution :=
  Execution.ofList [.alloc 0 0 1 0 0 1 .data 0 0 (fun _ => none), .grant 0 1 ⟨0, 0, true, 0⟩ none] (fun _ => 0)

/-- B's outside clearance can be violated. -/
theorem outsideCleared_refutable : ∃ x outside clearance, ¬ OutsideCleared x outside clearance := by
  refine ⟨xGrantUp, fun _ => true, fun _ => 0, fun h => ?_⟩
  have hl := h 1 0 1 ⟨0, 0, true, 0⟩ (Or.inl ⟨none, rfl⟩) rfl 1 (Or.inl ⟨0, 1, 0, .data, 0, ⟨0, 0, _, rfl⟩⟩)
  exact absurd hl (Nat.not_succ_le_zero 0)

/-- B's declared clauses can be violated: a run reaching a clause that does not hold. -/
theorem clausesKept_refutable : ∃ x, ¬ ClausesKept x := by
  refine ⟨Execution.ofList [.clause 0 false] (fun _ => 0), fun h => ?_⟩
  cases h 0 0 false rfl

/-- A run that takes a lock and then spends five time units holding it. -/
def xHold : Execution :=
  Execution.ofList [.lockAcquire 0 7 0, .alloc 0 0 1 0 0 0 .data 0 5 (fun _ => none)] (fun _ => 0)

/-- B's hold-time limit can be violated. -/
theorem holdWithin_refutable : ∃ x holdLimit, ¬ HoldWithin x holdLimit := by
  refine ⟨xHold, fun _ => some 0, fun h => ?_⟩
  have hw := h 0 0 7 0 0 rfl rfl [1] (List.pairwise_singleton _ 1) (by
    intro k hk
    rw [List.mem_singleton] at hk
    subst hk
    refine ⟨⟨_, rfl, rfl⟩, ⟨Nat.zero_lt_one, _, _, rfl, rfl, rfl⟩, noCrashBetween_ofList rfl, fun j hj1 hj2 => ?_⟩
    obtain ⟨h1, _⟩ := hj1
    obtain ⟨h2, _⟩ := hj2
    omega)
  have h1 : xHold.durAt 1 = 5 := rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1] at hw
  omega

end Gabbro.Core.Axiomatic
