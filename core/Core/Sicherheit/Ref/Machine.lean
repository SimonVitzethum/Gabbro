module

/-
  The reference machine `Ref` (PERFECT-MODEL §2.7): the one small vocabulary in which every guarantee is
  stated. It is a TRACE semantics. A step records what happened and updates the state; it checks nothing.
  The guarantees are predicates over runs (`Core.Ref.Properties`), so a run can violate them.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Function update; defined here so the trusted vocabulary imports nothing. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

abbrev Loc := Nat
abbrev Ctx := Nat
abbrev Domain := Nat
/-- A label; `0` is public, larger is more secret. -/
abbrev Label := Nat

inductive Kind where
  | data
  | key
  | nonce
  deriving DecidableEq

/-- A memory cell: value, owner, generation, label, kind; `live` is false after a free. -/
structure Cell where
  value : Nat
  owner : Domain
  gen : Nat
  label : Label
  kind : Kind
  live : Bool

/-- The authority to one location in one generation. -/
structure Cap where
  loc : Loc
  gen : Nat
  write : Bool
  deriving DecidableEq

/-- RC11 memory orders. -/
inductive Order where
  | na
  | rlx
  | acq
  | rel
  | acqRel
  | sc
  deriving DecidableEq

def Order.acquires : Order → Bool
  | .acq | .acqRel | .sc => true
  | _ => false

def Order.releases : Order → Bool
  | .rel | .acqRel | .sc => true
  | _ => false

def Order.atomic : Order → Bool
  | .na => false
  | _ => true

inductive AccessKind where
  | read
  | write
  | rmw
  deriving DecidableEq

def AccessKind.writes : AccessKind → Bool
  | .read => false
  | _ => true

/-- An RC11 access event; a read names the write event it reads from. -/
structure Event where
  ctx : Ctx
  kind : AccessKind
  loc : Loc
  order : Order
  value : Nat
  rf : Option Nat

/-- A message to or from the outside, with the label of its data. -/
structure Msg where
  qid : Nat
  label : Label
  payload : Nat
  deriving DecidableEq

/-- One step: it records an event and a duration; nothing is checked. -/
inductive Step where
  | alloc (c : Ctx) (loc : Loc) (label : Label) (kind : Kind) (dur : Nat)
  | free (c : Ctx) (loc : Loc) (dur : Nat)
  /-- An access; `valueLabel` is the label of a written value, `answerUsed` the answer an effect depends on. -/
  | access (c : Ctx) (ev : Event) (valueLabel : Label) (answerUsed : Option Msg) (dur : Nat)
  /-- A send to a party that may read data up to `channel`; `released` marks a declared release. -/
  | send (c : Ctx) (m : Msg) (channel : Label) (released : Bool)
  | recv (c : Ctx) (m : Msg)
  | grant (c d : Ctx) (cap : Cap)
  | clockRead (c : Ctx) (observed : Nat)
  /-- A cryptographic operation using a key cell and, if given, a nonce cell. -/
  | crypto (c : Ctx) (key : Loc) (nonce : Option Loc) (dur : Nat)

/-- The state. `dom` gives the domain of a context; `elapsed` is the summed duration per domain. -/
structure State where
  mem : Loc → Option Cell
  held : Ctx → List Cap
  dom : Ctx → Domain
  events : List Event
  answered : List Msg
  elapsed : Domain → Nat
  nonceUses : Loc → Nat

def State.empty (dom : Ctx → Domain) : State where
  mem := fun _ => none
  held := fun _ => []
  dom := dom
  events := []
  answered := []
  elapsed := fun _ => 0
  nonceUses := fun _ => 0

def Step.actor : Step → Option Ctx
  | .alloc c .. => some c
  | .free c .. => some c
  | .access c .. => some c
  | .send c .. => some c
  | .recv c .. => some c
  | .grant c .. => some c
  | .clockRead c .. => some c
  | .crypto c .. => some c

def Step.dur : Step → Nat
  | .alloc _ _ _ _ d => d
  | .free _ _ d => d
  | .access _ _ _ _ d => d
  | .crypto _ _ _ d => d
  | _ => 0

/-- The state after one step. -/
def Step.apply (s : State) : Step → State
  | .alloc c loc label kind dur =>
      let gen := match s.mem loc with
        | none => 0
        | some cell => cell.gen + 1
      { s with
        mem := upd s.mem loc
          (some { value := 0, owner := s.dom c, gen := gen, label := label, kind := kind, live := true })
        held := upd s.held c ({ loc := loc, gen := gen, write := true } :: s.held c)
        elapsed := upd s.elapsed (s.dom c) (s.elapsed (s.dom c) + dur) }
  | .free c loc dur =>
      { s with
        mem := upd s.mem loc ((s.mem loc).map fun cell => { cell with live := false })
        elapsed := upd s.elapsed (s.dom c) (s.elapsed (s.dom c) + dur) }
  | .access c ev _ _ dur =>
      { s with
        events := s.events ++ [ev]
        mem := if ev.kind.writes then
            upd s.mem ev.loc ((s.mem ev.loc).map fun cell => { cell with value := ev.value })
          else s.mem
        elapsed := upd s.elapsed (s.dom c) (s.elapsed (s.dom c) + dur) }
  | .send .. => s
  | .recv _ m => { s with answered := s.answered ++ [m] }
  | .grant _ d cap => { s with held := upd s.held d (cap :: s.held d) }
  | .clockRead .. => s
  | .crypto c _ nonce dur =>
      { s with
        nonceUses := match nonce with
          | none => s.nonceUses
          | some n => upd s.nonceUses n (s.nonceUses n + 1)
        elapsed := upd s.elapsed (s.dom c) (s.elapsed (s.dom c) + dur) }

/-- A run is a list of steps. -/
abbrev Run := List Step

def State.after (s : State) (steps : Run) : State := steps.foldl Step.apply s

/-- `P` holds at every step of the run, on the state before the step. -/
def AllSteps (init : State) (steps : Run) (P : State → Step → Prop) : Prop :=
  ∀ k st, steps[k]? = some st → P (init.after (steps.take k)) st

/-- Program order: same context, earlier index. -/
def Po (es : List Event) (i j : Nat) : Prop :=
  i < j ∧ ∃ a b, es[i]? = some a ∧ es[j]? = some b ∧ a.ctx = b.ctx

/-- Synchronises-with: a releasing write read by an acquiring read. -/
def Sw (es : List Event) (i j : Nat) : Prop :=
  ∃ w r, es[i]? = some w ∧ es[j]? = some r ∧ r.rf = some i ∧
    w.kind.writes = true ∧ w.order.releases = true ∧ r.order.acquires = true

/-- Happens-before: the transitive closure of program order and synchronises-with. -/
inductive HB (es : List Event) : Nat → Nat → Prop
  | po {i j} : Po es i j → HB es i j
  | sw {i j} : Sw es i j → HB es i j
  | trans {i j k} : HB es i j → HB es j k → HB es i k

/-- Two events of different contexts conflict on a location when one writes it. -/
def Conflict (a b : Event) : Prop :=
  a.loc = b.loc ∧ a.ctx ≠ b.ctx ∧ (a.kind.writes = true ∨ b.kind.writes = true)

/-- A data race: conflicting events, one non-atomic, unordered by happens-before. -/
def Race (es : List Event) (i j : Nat) : Prop :=
  ∃ a b, es[i]? = some a ∧ es[j]? = some b ∧ Conflict a b ∧
    (a.order.atomic = false ∨ b.order.atomic = false) ∧ ¬ HB es i j ∧ ¬ HB es j i

end Gabbro.Core.Ref
