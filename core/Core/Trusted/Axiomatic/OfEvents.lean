module

public import Core.Trusted.Axiomatic.Consistent

/-
  The event graph of a sequential interleaving. A run of a machine that executes one step at a time
  is a list of events; machine B reads it as a graph: events of one context are ordered by their
  position, a lock is handed from each release to the next acquire of the same lock a marked point to every later
  requirement of it and a granted handle to every later event of its receiver, every event to a later crash and a crash
  to every later event, a free
  to every later allocation that reuses its memory, a question to every later answer to it, a wait for a
  lock to every later wait for it (taking a ticket is an atomic read-modify-write of the ticket counter), and
  every other
  synchronisation is derived from the events themselves (`Sw`). This is how a model run is turned into
  an execution of B; nothing about the machine that produced the list is needed.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref
/-- The handoff edges of an event function: a lock handed from each release to the next acquire of the
    same lock, a marked point to every later requirement of it, a granted or shared handle to every later
    event of its receiver, every event to a later crash and a crash to every later event, a free to every
    later allocation that reuses its memory (the extent the free releases is the one the last creation of
    the freed cell before the free gave it, as in A), a question to every later answer to it, a wait for a lock to
    every later wait for it. This is the one handoff relation `ExecutionOf` admits: an execution may not
    carry additional handoff edges (they would manufacture happens-before the events do not justify). -/
def canonicalHandoff (event : Nat → Option Ev) : Nat → Nat → Prop :=
  fun i j => i < j ∧
    ((∃ c c' l rank, event i = some (.lockRelease c l) ∧ event j = some (.lockAcquire c' l rank) ∧
      ∀ k, i < k → k < j → ∀ c'' r, event k ≠ some (.lockRelease c'' l) ∧ event k ≠ some (.lockAcquire c'' l r)) ∨
    (∃ c c' p, event i = some (.mark c p) ∧ event j = some (.require c' p)) ∨
    (∃ c d h a shp e, event i = some (.grant c d h a shp) ∧ event j = some e ∧ e.ctx = d) ∨
    ((∃ e, event i = some e) ∧ (event j = some .crash ∨ event j = some .crashWarm)) ∨
    (∃ c d h shp e, event i = some (.share c d h shp) ∧ event j = some e ∧ e.ctx = d) ∨
    (∃ (c : Ctx) (h : Handle) (d sz a shp : Nat) (c2 : Ctx) (b s g o l : Nat) (k : CellKind) (p du : Nat) (ly : (Nat →
      Option (Nat × Nat))),
      event i = some (.free c h d shp) ∧ a < i ∧
      (∃ (c' : Ctx) (o' l' : Nat) (k' : CellKind) (p' d' shp' : Nat) (ly' : (Nat → Option (Nat × Nat))),
        (event a = some (.alloc c' h.base sz h.gen o' l' k' p' d' ly' shp') ∨
          ∃ content, event a = some (.allocFresh c' h.base sz h.gen o' l' k' p' d' ly' shp' content)) ∧
        ∀ (a' : Nat) (c'' : Ctx) (sz'' o'' l'' : Nat) (k'' : CellKind) (p'' d'' shp'' : Nat)
          (ly'' : (Nat → Option (Nat × Nat))),
          a < a' → a' < i → event a' ≠ some (.alloc c'' h.base sz'' h.gen o'' l'' k'' p'' d'' ly'' shp'') ∧
            ∀ content, event a' ≠ some (.allocFresh c'' h.base sz'' h.gen o'' l'' k'' p'' d'' ly'' shp'' content)) ∧
      ∃ shp2, (event j = some (.alloc c2 b s g o l k p du ly shp2) ∨
        ∃ content, event j = some (.allocFresh c2 b s g o l k p du ly shp2 content)) ∧
        b < h.base + sz ∧ h.base < b + s) ∨
    (∃ c q m, event i = some (.ask c q) ∧ event j = some (.recv c m) ∧ m.qid = q) ∨
    ((event i = some .crash ∨ event i = some .crashWarm) ∧ ∃ e, event j = some e) ∨
    (∃ c c' l, event i = some (.lockWait c l) ∧ event j = some (.lockWait c' l)))
/-- The `i`-th event of an event list, if there is one. -/
def Execution.ofList (evs : List Ev) (dom0 : Ctx → Nat) (dur : Option (Nat × Nat) := none)
    (img0 : Nat → Nat := fun _ => 0) (ua0 : Nat → Nat := fun _ => 0) : Execution where
  size := evs.length
  event := fun i => evs[i]?
  po := fun i j => i < j ∧ ∃ a b, evs[i]? = some a ∧ evs[j]? = some b ∧ a.ctx = b.ctx ∧ a.ofHw = false ∧
    b.ofHw = false
  handoff := canonicalHandoff (fun i => evs[i]?)
  domain0 := dom0
  durRegion := dur
  img0 := img0
  ua0 := ua0

end Gabbro.Core.Axiomatic
