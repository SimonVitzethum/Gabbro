module

/-
  The event vocabulary shared by the two independent trusted base machines. Machine A (`Machine`) is
  operational and records events as steps; machine B (`Axiomatic`) is axiomatic and records events as a
  finite graph. Both speak about the same addresses, contexts, memory orders, access kinds and access
  events. Nothing here decides, checks or executes anything: the file is a pure move of the definitions
  that used to live in `Machine`, so all pinned names stay unchanged.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Data of label `a` may flow to label `b`: the compartments of `a` (its bits) are among those of `b`. -/
abbrev Flows (a b : Nat) : Prop := a &&& b = a

/-- The label of data computed from data of labels `a` and `b`: all compartments of both. -/
def joinLabel (a b : Nat) : Nat := a ||| b

/-- An address. -/
abbrev Loc := Nat

/-- An address computed from a base and an offset: it wraps around at `2 ^ 64`, as the processor's address
    arithmetic does, so an offset can reach every word, below the base too. -/
def wrapLoc (a : Nat) : Loc := a % 2 ^ 64

/-- The layout of memory the outside provides: a slot of type zero and width one at every word of the cell.
    The host maps words; it chooses no types, so a program reads and writes such memory as plain words. -/
def rawLayout (size : Nat) : Nat → Option (Nat × Nat) := fun off => if off < size then some (0, 1) else none

/-- Layout well-formedness of a cell of `size` words with `layout`: every slot the layout declares
    anywhere has positive width, and a slot at an offset inside the cell ends inside the cell.
    Convention (the start convention): `layout off` is defined only where a slot begins, so an interior
    word of a multi-word slot, a padding word and an untyped field are `none` there; the offsets at or
    past the cell's end declare no slot of this cell (the elaborated layouts are total there by
    construction, and no access of this cell reaches them). -/
def LayoutOk (size : Nat) (layout : Nat → Option (Nat × Nat)) : Prop :=
  ∀ off ty w, layout off = some (ty, w) → 0 < w ∧ (off < size → off + w ≤ size)

/-- A context identifier. -/
abbrev Ctx := Nat

/-- RC11 memory orders, from non-atomic to sequentially consistent. -/
inductive Order where
  | na
  | rlx
  | acq
  | rel
  | acqRel
  | sc
  deriving DecidableEq

/-- Whether an order acquires, i.e. may read a releasing write synchronises-with. -/
def Order.acquires : Order → Bool
  | .acq | .acqRel | .sc => true
  | _ => false

/-- Whether an order releases, i.e. may be read by an acquiring read. -/
def Order.releases : Order → Bool
  | .rel | .acqRel | .sc => true
  | _ => false

/-- Whether an order is atomic; only `na` is not. -/
def Order.atomic : Order → Bool
  | .na => false
  | _ => true

/-- The shape of a memory access: a read, a write or a read-modify-write. -/
inductive AccessKind where
  | read
  | write
  | rmw
  deriving DecidableEq

/-- Whether an access kind writes memory; only a plain read does not. -/
def AccessKind.writes : AccessKind → Bool
  | .read => false
  | _ => true

/-- An RC11 access event at an address; a read names the write event it reads from; `label` is the label
    of the data a write stores. -/
structure Event where
  ctx : Ctx
  kind : AccessKind
  loc : Loc
  order : Order
  value : Nat
  rf : Option Nat
  width : Nat
  ty : Nat
  label : Nat := 0

/-- One choice of a transient run, as the hardware (trained by the environment) makes it: execute the next
    instruction, let a load take the entry `i` of the words held before an update (A keeps them in
    `State.bypass`, B reads them off its events in `Execution.bypassAt`, newest first), send the run to an
    address, feed a load from the entry `i` of the run's own stores, pass a lock another context holds or a
    join of a context that has not ended as if it had succeeded, or let an allocation hand over a cell at any
    base (the allocator runs transiently and returns the head of its free list, a cell another domain freed). A script
    of these names every choice of a run
    and no value. -/
inductive TChoice where
  | step
  | stale (i : Nat)
  | redirect (pc : Nat)
  | forward (i : Nat)
  | pass
  | alloc (base : Nat)
  /-- A load takes the word memory holds now at the address `a`, where the core predicts load addresses or
      values (as Apple's load-address and load-value predictors), samples its buffers, or where speculation
      does not follow the code (another process reading through the host's speculation). -/
  | current (a : Nat)

/-- The list without repeated elements (the last of equal ones kept). -/
def distinct {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => if a ∈ l then distinct l else a :: distinct l

/-- The life state of an allocation: live, freed, or quarantined (never usable again). Shared by both
    base machines (A's cell table, B's recorded cells), so it lives with the shared vocabulary. -/
inductive CellState where
  | live
  | freed
  | quarantined
  deriving DecidableEq

end Gabbro.Core.Ref
