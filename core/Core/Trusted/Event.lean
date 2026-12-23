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
/-- A purpose with bit 63 is a tag purpose: its keys serve the keyed hash only, any number of times, and a tag keeps the
label of its data. A key of any other purpose serves once without a nonce, and that one tag is a release's result. -/
abbrev TagPurpose (purpose : Nat) : Prop := 2 ^ 63 ≤ purpose

/-- An address computed from a base and an offset: it wraps around at `2 ^ 64`, as the processor's address
    arithmetic does, so an offset can reach every word, below the base too. -/
def wrapLoc (a : Nat) : Loc := a % 2 ^ 64

/-- The layout of memory the outside provides: a slot of type zero and width one at every word of the cell.
    The host maps words; it chooses no types, so a program reads and writes such memory as plain words. -/
def rawLayout (size : Nat) : Nat → Option (Nat × Nat) := fun off => if off < size then some (0, 1) else none

/-- Layout well-formedness of a cell of `size` words with `layout`: every slot the layout declares
    inside the cell has positive width and ends inside the cell.
    Convention (the start convention): `layout off` is defined only where a slot begins, so an interior
    word of a multi-word slot, a padding word and an untyped field are `none` there; the offsets at or
    past the cell's end declare no slot of this cell (the elaborated layouts are total there by
    construction, and no access of this cell reaches them). -/
def LayoutOk (size : Nat) (layout : Nat → Option (Nat × Nat)) : Prop :=
  ∀ off ty w, off < size → layout off = some (ty, w) → 0 < w ∧ off + w ≤ size

/-- A context identifier. -/
abbrev Ctx := Nat
/-- The bus side of the device `c`: the outside party the device is once it is compromised. No register of a program
    holds its number (`2 ^ 64` and up), and no declaration names it. -/
def busSide (c : Ctx) : Ctx := c + 2 ^ 64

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

/-- Whether two access events agree in every field (no `DecidableEq` is derived for `Event`). -/
def Event.same (a b : Event) : Bool :=
  decide (a.ctx = b.ctx) && decide (a.kind = b.kind) && decide (a.loc = b.loc) &&
    decide (a.order = b.order) && decide (a.value = b.value) && decide (a.rf = b.rf) &&
    decide (a.width = b.width) && decide (a.ty = b.ty) && decide (a.label = b.label)

/-- One choice of a transient run, as the hardware (trained by the environment) makes it: execute the next
    instruction, let a load take entry `i` of words held before an update (A `State.bypass`, B
    `Execution.bypassAt`, newest first), send the run to an address, feed a load from entry `i` of the
    run's own stores, sample a register of another context from the shared register file,
    let a division or remainder take a stale quotient from the register file or any value at the top label (`divStale`),
    pass a lock held by another or an unended join as if succeeded, or let an allocation
    hand over a cell at any base (transient allocator returns its free-list head). A script of these names
    every choice, and no value but a stale quotient of unknown provenance. -/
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
  /-- A transient load samples number register `r` of context `c` as the core's register file
    holds it where the run stands (the Zenbleed class: a transient run reads a neighbour's
    number registers through the shared register file; handle registers are not sampled —
    they have no number encoding in the model): the value and its label are those the register
    holds at that point, never lower. Gated exactly like `current`. -/
  | regSample (c : Ctx) (r : Nat)
  /-- A transient division or remainder takes a stale quotient the core forwards (AMD Zen 1's class):
    either (`some c`) the value register `r` of context `c` holds in the shared register file where the run
    stands, or (`none`) the number `r` itself, any value, at the top label (`1 <<< 64` joined with the operand
    and control labels), as a forwarded quotient of unknown provenance (on S the divider's latch value, which
    this case covers) — labelled never lower than the join, and at top in the second case so no leg can rely on
    it. Gated like `current`, and additionally unless division results are safe from stale forwarding. -/
  | divStale (c : Option Ctx) (r : Nat)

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
