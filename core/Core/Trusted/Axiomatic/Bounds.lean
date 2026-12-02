module

public import Core.Trusted.Axiomatic.Execution

/-
  Memory limits in machine B, stated over the event graph alone: at every event, the cells a domain owns
  that are alive there (created before it in happens-before, not ended before it) take together at most the
  domain's declared limit.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The size of the cell created by event `a`, or zero when `a` creates none. -/
def Execution.allocSize (x : Execution) (a : Nat) : Nat :=
  match x.event a with
  | some (.alloc _ _ size _ _ _ _ _ _) => size
  | _ => 0

/-- Memory limits: at every event `i`, every duplicate-free list of creation events of cells owned by a
    domain with a declared limit and alive at `i` has sizes summing to at most that limit. -/
def MemoryWithin (x : Execution) (limit : Nat → Option Nat) : Prop :=
  ∀ i d lim, limit d = some lim → ∀ cs : List Nat, cs.Nodup →
    (∀ a ∈ cs, ∃ c base size gen label kind purpose dur,
      x.event a = some (.alloc c base size gen d label kind purpose dur) ∧ x.LiveAt i base gen) →
    (cs.map x.allocSize).sum ≤ lim

end Gabbro.Core.Axiomatic
