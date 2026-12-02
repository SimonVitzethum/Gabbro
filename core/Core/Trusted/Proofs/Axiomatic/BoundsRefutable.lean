module

public import Core.Trusted.Axiomatic.Bounds
public import Core.Trusted.Axiomatic.OfEvents

/-
  The memory limit of machine B is not decoration: one live cell of one word in a domain whose limit is
  zero violates it.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A run that creates one cell of one word and then fences. -/
def xMem : Execution :=
  Execution.ofList [.alloc 0 0 1 0 0 0 .data 0 0, .fence 0 .na] (fun _ => 0)

/-- Nothing ends a cell in the run. -/
theorem xMem_noEnds (f : Nat) : ¬ xMem.Ends f 0 0 := by
  intro hf
  rcases hf with ⟨c, h, d, he, _⟩ | ⟨c, h, he, _⟩ | ⟨c, h, he, _⟩ <;>
  · have hm := List.mem_of_getElem? he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 <;> cases h1

/-- The cell is alive at the fence. -/
theorem xMem_live : xMem.LiveAt 1 0 0 :=
  ⟨0, 1, 0, 0, .data, 0, ⟨0, 0, rfl⟩, Hb.po ⟨Nat.zero_lt_one, _, _, rfl, rfl, rfl⟩,
    fun f hf => (xMem_noEnds f hf).elim⟩

/-- B's memory limit can be violated. -/
theorem memoryWithin_refutable : ∃ x limit, ¬ MemoryWithin x limit := by
  refine ⟨xMem, fun _ => some 0, fun h => ?_⟩
  have hw := h 1 0 0 rfl [0] (List.pairwise_singleton _ 0) (by
    intro a ha
    rw [List.mem_singleton] at ha
    subst ha
    exact ⟨0, 0, 1, 0, 0, .data, 0, 0, rfl, xMem_live⟩)
  have h1 : xMem.allocSize 0 = 1 := rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1] at hw
  omega

end Gabbro.Core.Axiomatic
