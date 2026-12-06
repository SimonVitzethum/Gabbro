module

public import Core.Trusted.Axiomatic.Consistent

/-
  The event graph of a sequential interleaving. A run of a machine that executes one step at a time
  is a list of events; machine B reads it as a graph: events of one context are ordered by their
  position, a lock is handed from each release to the next acquire of the same lock a marked point to every later
  requirement of it and a granted handle to every later event of its receiver, every event to a later crash and a crash to every later event, a free
  to every later allocation that reuses its memory, a question to every later answer to it, a wait for a
  lock to every later wait for it (taking a ticket is an atomic read-modify-write of the ticket counter), and
  every other
  synchronisation is derived from the events themselves (`Sw`). This is how a model run is turned into
  an execution of B; nothing about the machine that produced the list is needed.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The `i`-th event of an event list, if there is one. -/
def Execution.ofList (evs : List Ev) (dom0 : Ctx → Nat) (dur : Option (Nat × Nat) := none) : Execution where
  size := evs.length
  event := fun i => evs[i]?
  po := fun i j => i < j ∧ ∃ a b, evs[i]? = some a ∧ evs[j]? = some b ∧ a.ctx = b.ctx ∧ a.ofHw = false ∧
    b.ofHw = false
  handoff := fun i j => i < j ∧
    ((∃ c c' l rank, evs[i]? = some (.lockRelease c l) ∧ evs[j]? = some (.lockAcquire c' l rank) ∧
      ∀ k, i < k → k < j → ∀ c'' r, evs[k]? ≠ some (.lockRelease c'' l) ∧ evs[k]? ≠ some (.lockAcquire c'' l r)) ∨
    (∃ c c' p, evs[i]? = some (.mark c p) ∧ evs[j]? = some (.require c' p)) ∨
    (∃ c d h a e, evs[i]? = some (.grant c d h a) ∧ evs[j]? = some e ∧ e.ctx = d) ∨
    ((∃ e, evs[i]? = some e) ∧ evs[j]? = some .crash) ∨
    (∃ c d h e, evs[i]? = some (.share c d h) ∧ evs[j]? = some e ∧ e.ctx = d) ∨
    (∃ (c : Ctx) (h : Handle) (d sz a : Nat) (c2 : Ctx) (b s g o l : Nat) (k : CellKind) (p du : Nat) (ly : (Nat → Option (Nat × Nat))),
      evs[i]? = some (.free c h d) ∧
      (∃ (c' : Ctx) (o' l' : Nat) (k' : CellKind) (p' d' : Nat) (ly' : (Nat → Option (Nat × Nat))),
        evs[a]? = some (.alloc c' h.base sz h.gen o' l' k' p' d' ly')) ∧
      evs[j]? = some (.alloc c2 b s g o l k p du ly) ∧ b < h.base + sz ∧ h.base < b + s) ∨
    (∃ c q m, evs[i]? = some (.ask c q) ∧ evs[j]? = some (.recv c m) ∧ m.qid = q) ∨
    (evs[i]? = some .crash ∧ ∃ e, evs[j]? = some e) ∨
    (∃ c c' l, evs[i]? = some (.lockWait c l) ∧ evs[j]? = some (.lockWait c' l)))
  domain0 := dom0
  durRegion := dur

end Gabbro.Core.Axiomatic
