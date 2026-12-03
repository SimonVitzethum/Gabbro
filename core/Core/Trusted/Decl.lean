module

public import Core.Trusted.Machine

/-
  What a program declares, as the trusted base reads it. Every guarantee that depends on a declaration
  (constant-time comparison, budgets, memory limits, clauses, crash recovery, the outside parties, the
  releases) reads
  it from here, never from a value the machine reports at a step. A machine therefore cannot make a leg
  hold by reporting a convenient value: a clause is evaluated in the state, a limit is measured from the
  state, and which contexts are outside parties is fixed before the run.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The declarations of one program. -/
structure Decl where
  /-- The fixed duration of every constant-time comparison. -/
  constDuration : Nat
  /-- The time budget of each domain, if it declares one. -/
  budget : Domain → Option Nat
  /-- The memory limit of each domain (live bytes, frames included), if it declares one. -/
  memLimit : Domain → Option Nat
  /-- The longest time each lock may be held, measured in its holder's domain, if it declares one. -/
  holdLimit : Lock → Option Nat
  /-- The declared recovery invariant: it must hold of the durable contents whenever a crash can come. -/
  recover : (Loc → Nat) → Bool
  /-- The contexts that are outside parties (other software, peers, devices outside the image). The
      machine must let them act arbitrarily (`Realization.outsideFree`). -/
  outside : Ctx → Bool
  /-- The highest label each outside party may receive, by a send or by a handle granted to it. -/
  clearance : Ctx → Nat
  /-- The declared releases: context `c` may release data of any label on channel `ch` when `release c ch`.
      A send marked as a release is allowed only there, and only there is it not an observation. -/
  release : Ctx → Nat → Bool
  /-- The level of each domain: the contexts of a domain of level at most `ℓ` belong to the observer at
      level `ℓ`, so what they read and the clock they see must not depend on secrets above `ℓ`. -/
  level : Domain → Nat
  /-- The program declares itself deterministic: the same answers give the same messages. -/
  deterministic : Bool

/-- The live allocations of domain `d` in `s` together take at most `lim` words: every duplicate-free list
    of bases of live cells owned by `d` has sizes summing to at most `lim`. -/
def LiveWithin (s : State) (d : Domain) (lim : Nat) : Prop :=
  ∀ bs : List Loc, bs.Nodup → (∀ b ∈ bs, ∃ cell, s.cells b = some cell ∧ cell.state = .live ∧ cell.owner = d) →
    (bs.map fun b => (s.cells b).elim 0 Cell.size).sum ≤ lim

end Gabbro.Core.Ref
