module

public import Core.Trusted.Event

/-
  The reference machine `Ref` (PERFECT-MODEL §2.7): the one small vocabulary in which every guarantee is
  stated. It is a TRACE semantics. A step records what happened and updates the state; it checks nothing.
  The guarantees are predicates over runs (`Core.Trusted.Properties`), so a run can violate them.
  The event vocabulary lives in `Event`, shared with the independent axiomatic base machine.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Function update; defined here so the trusted vocabulary imports nothing. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

/-- A security domain. -/
abbrev Domain := Nat
/-- A label; `0` is public, larger is more secret. -/
abbrev Label := Nat
/-- A lock name. -/
abbrev Lock := Nat
/-- A device name. -/
abbrev Dev := Nat
/-- A device phase. -/
abbrev Phase := Nat
/-- A barrier group name. -/
abbrev GroupId := Nat

/-- What an allocation holds: data, a key, a nonce, or device registers. -/
inductive Kind where
  | data
  | key
  | nonce
  | device
  deriving DecidableEq

/-- The execution status of a context. -/
inductive Status where
  | running
  | waiting
  | suspended
  | stopped
  deriving DecidableEq

/-- The life state of an allocation: live, freed, or quarantined (never usable again). -/
inductive CellState where
  | live
  | freed
  | quarantined
  deriving DecidableEq

/-- An allocation `[base, base + size)` with owner, generation, label, kind and (for keys) purpose. -/
structure Cell where
  size : Nat
  owner : Domain
  gen : Nat
  label : Label
  kind : Kind
  purpose : Nat
  state : CellState

/-- A handle: the authority to the allocation at `loc` in one generation. `rights` is a bit set of
    additional rights (beyond `write`); `protect` may only shrink it. -/
structure Cap where
  loc : Loc
  gen : Nat
  write : Bool
  rights : Nat := 0
  deriving DecidableEq

/-- A message to or from the outside, with the label of its data. -/
structure Msg where
  qid : Nat
  label : Label
  payload : Nat
  deriving DecidableEq

/-- One step: it records an event; nothing is checked. `authBy` is the answer that authorises an effect. -/
inductive Step where
  | alloc (c : Ctx) (base size : Nat) (label : Label) (kind : Kind) (purpose : Nat) (dur : Nat)
  | free (c : Ctx) (via : Cap) (dur : Nat)
  /-- An access through the handle `via`. -/
  | access (c : Ctx) (via : Cap) (ev : Event) (authBy : Option Msg) (dur : Nat)
  /-- A send to a party that may read data up to `channel`; `released` marks a declared release. -/
  | send (c : Ctx) (m : Msg) (channel : Label) (released : Bool) (authBy : Option Msg)
  | recv (c : Ctx) (m : Msg)
  /-- A grant moves the handle from `c` to `d`. -/
  | grant (c d : Ctx) (cap : Cap) (authBy : Option Msg)
  | quarantine (c : Ctx) (via : Cap)
  | endCtx (c : Ctx)
  | spawn (c c' : Ctx) (d : Domain)
  | join (c c' : Ctx)
  | switchDomain (c : Ctx) (d : Domain)
  | clockRead (c : Ctx) (observed : Nat)
  /-- A cryptographic operation with a key handle, an optional nonce cell, the purpose it is used for and
      the outside answer that chose its algorithm, if any. -/
  | crypto (c : Ctx) (key : Cap) (nonce : Option Loc) (purpose : Nat) (algoFrom : Option Msg) (dur : Nat)
  /-- The sanctioned way for a key to leave: wrapped into the cell at `dest`. -/
  | wrap (c : Ctx) (key : Cap) (dest : Loc)
  /-- Acquire the lock `l` at the declared rank; a held lock of another context is joined, not seized. -/
  | lockAcquire (c : Ctx) (l : Lock) (rank : Nat)
  /-- Release the lock `l`. -/
  | lockRelease (c : Ctx) (l : Lock)
  /-- Register the question `qid` with the outside. -/
  | ask (c : Ctx) (qid : Nat)
  /-- Change the phase of the device `dev`. -/
  | devicePhase (c : Ctx) (dev : Dev) (phase : Phase)
  /-- Move a context to the suspended status. -/
  | suspend (c : Ctx)
  /-- Resume a context on the core `core`. -/
  | resume (c : Ctx) (core : Nat)
  /-- Stop the core `core` occupied by a context. -/
  | stopCore (c : Ctx) (core : Nat)
  /-- Make the current contents of the cell of `via` durable. -/
  | persist (c : Ctx) (via : Cap)
  /-- A crash restores the last durable contents. -/
  | crash
  /-- Compare two cell values at a fixed, value-independent duration. -/
  | ctEq (c : Ctx) (a b : Loc) (dur : Nat)
  /-- A context reaches the barrier of its group. -/
  | barrier (c : Ctx) (grp : GroupId)
  /-- Shrink the rights of the handle `via`. -/
  | protect (c : Ctx) (via : Cap) (rights : Nat)
  /-- Declare the state `s` as a jump target. -/
  | declare (c : Ctx) (s : Nat)
  /-- Jump to the declared state `s`. -/
  | jump (c : Ctx) (s : Nat)
  /-- A memory-ordering fence; an event without a location. -/
  | fence (c : Ctx) (order : Order)
  /-- Revoke a lent handle. -/
  | revoke (c : Ctx) (via : Cap)
  /-- Erase the contents of `via` to zero. -/
  | erase (c : Ctx) (via : Cap)
  /-- Take a handle back: erase its cell, then quarantine it, in that order. -/
  | takeBack (c : Ctx) (via : Cap)
  /-- A context arrives at the barrier of its group; passing it is `barrier`. -/
  | arrive (c : Ctx) (grp : GroupId)

/-- The state. `word` holds the contents, `dom` the domain of a context, `elapsed` the summed duration
    per domain, `noncesSeen` the (key, nonce value) pairs used, `arrived` and `passed` how often each
    context arrived at and passed the barrier of each group, `unpersisted` the
    addresses written since a persist of their cell. -/
structure State where
  cells : Loc → Option Cell
  word : Loc → Nat
  held : Ctx → List Cap
  dom : Ctx → Domain
  ended : Ctx → Bool
  events : List Event
  answered : List Msg
  elapsed : Domain → Nat
  noncesSeen : List (Loc × Nat)
  locks : Lock → Option (Ctx × Nat)
  lockQueue : Lock → List Ctx
  asked : List Nat
  status : Ctx → Status
  coreOf : Ctx → Nat
  durable : Loc → Nat
  devPhase : Dev → Phase
  declared : List Nat
  groupMembers : GroupId → List Ctx
  arrived : GroupId → Ctx → Nat
  passed : GroupId → Ctx → Nat
  unpersisted : List Loc

/-- The start state: no allocation, no event, every context running in its domain `dom c`. -/
def State.empty (dom : Ctx → Domain) : State where
  cells := fun _ => none
  word := fun _ => 0
  held := fun _ => []
  dom := dom
  ended := fun _ => false
  events := []
  answered := []
  elapsed := fun _ => 0
  noncesSeen := []
  locks := fun _ => none
  lockQueue := fun _ => []
  asked := []
  status := fun _ => .running
  coreOf := fun _ => 0
  durable := fun _ => 0
  devPhase := fun _ => 0
  declared := []
  groupMembers := fun _ => []
  arrived := fun _ _ => 0
  passed := fun _ _ => 0
  unpersisted := []

/-- The duration a step charges to the domain of its context; steps without a duration charge zero. -/
def Step.dur : Step → Nat
  | .alloc _ _ _ _ _ _ d => d
  | .free _ _ d => d
  | .access _ _ _ _ d => d
  | .crypto _ _ _ _ _ d => d
  | .ctEq _ _ _ d => d
  | _ => 0

/-- Charge the duration of a step to the domain of its context. -/
def State.charge (s : State) (c : Ctx) (dur : Nat) : State :=
  { s with elapsed := upd s.elapsed (s.dom c) (s.elapsed (s.dom c) + dur) }

/-- The state after one step. A new allocation starts with all its words zero, so no data of an
    earlier owner of the same addresses is visible through it. -/
def Step.apply (s : State) : Step → State
  | .alloc c base size label kind purpose dur =>
      let gen : Nat := (s.cells base).elim 0 fun cell => cell.gen + 1
      ({ s with
        cells := upd s.cells base (some
          { size := size, owner := s.dom c, gen := gen, label := label, kind := kind, purpose := purpose,
            state := .live })
        word := fun l => if base ≤ l ∧ l < base + size then 0 else s.word l
        held := upd s.held c ({ loc := base, gen := gen, write := true } :: s.held c) }).charge c dur
  | .free c via dur =>
      ({ s with cells := upd s.cells via.loc ((s.cells via.loc).map fun (cell : Cell) => { cell with state := .freed }) }).charge c dur
  | .access c _ ev _ dur =>
      ({ s with
        events := s.events ++ [ev]
        word := if ev.kind.writes then upd s.word ev.loc ev.value else s.word
        unpersisted := if ev.kind.writes then ev.loc :: s.unpersisted else s.unpersisted }).charge c dur
  | .send .. => s
  | .recv _ m => { s with answered := s.answered ++ [m] }
  | .grant c d cap _ =>
      { s with held := upd (upd s.held c ((s.held c).filter fun x => decide (x ≠ cap))) d (cap :: s.held d) }
  | .quarantine _ via =>
      { s with cells := upd s.cells via.loc ((s.cells via.loc).map fun (cell : Cell) => { cell with state := .quarantined }) }
  | .endCtx c => { s with ended := upd s.ended c true }
  | .spawn _ c' d => { s with dom := upd s.dom c' d }
  | .join .. => s
  | .switchDomain c d => { s with dom := upd s.dom c d }
  | .clockRead .. => s
  | .crypto c key nonce _ _ dur =>
      ({ s with
        noncesSeen := match nonce with
          | none => s.noncesSeen
          | some n => (key.loc, s.word n) :: s.noncesSeen }).charge c dur
  | .wrap .. => s
  | .lockAcquire c l rank =>
      let q := s.lockQueue l
      let free := s.locks l = none
      { s with
        locks := upd s.locks l (if free then some (c, rank) else s.locks l)
        lockQueue := upd s.lockQueue l (if free then q.filter (fun c' => c' ≠ c) else if c ∈ q then q else q ++ [c]) }
  | .lockRelease c l => { s with locks := upd s.locks l none }
  | .ask _ qid => { s with asked := s.asked ++ [qid] }
  | .devicePhase _ dev phase => { s with devPhase := upd s.devPhase dev phase }
  | .suspend c => { s with status := upd s.status c .suspended }
  | .resume c core => { s with status := upd s.status c .running, coreOf := upd s.coreOf c core }
  | .stopCore c core => { s with status := upd s.status c .stopped, coreOf := upd s.coreOf c core }
  | .persist _ via =>
      let size : Nat := (s.cells via.loc).elim 1 fun cell => cell.size
      { s with
        durable := fun l => if via.loc ≤ l ∧ l < via.loc + size then s.word l else s.durable l
        unpersisted := s.unpersisted.filter fun l => !decide (via.loc ≤ l ∧ l < via.loc + size) }
  | .crash => { s with word := s.durable }
  | .ctEq c _ _ dur => s.charge c dur
  | .barrier c grp => { s with passed := upd s.passed grp (upd (s.passed grp) c (s.passed grp c + 1)) }
  | .protect c via rights =>
      { s with held := upd s.held c ((s.held c).map fun cap =>
          if cap.loc = via.loc ∧ cap.gen = via.gen then { cap with rights := rights } else cap) }
  | .declare _ st => { s with declared := s.declared ++ [st] }
  | .jump .. => s
  | .fence .. => s
  | .revoke c via =>
      { s with
        held := upd s.held c ((s.held c).filter fun x => x ≠ via)
        cells := upd s.cells via.loc ((s.cells via.loc).map fun (cell : Cell) => { cell with state := .quarantined }) }
  | .erase _ via => { s with word := upd s.word via.loc 0 }
  | .takeBack _ via =>
      { s with
        word := upd s.word via.loc 0
        cells := upd s.cells via.loc ((s.cells via.loc).map fun (cell : Cell) => { cell with state := .quarantined }) }
  | .arrive c grp => { s with arrived := upd s.arrived grp (upd (s.arrived grp) c (s.arrived grp c + 1)) }

/-- A run is a list of steps. -/
abbrev Run := List Step

/-- The state after a run, applying its steps from the left. -/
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

/-- Two events of different contexts conflict on an address when one writes it. -/
def Conflict (a b : Event) : Prop :=
  a.loc = b.loc ∧ a.ctx ≠ b.ctx ∧ (a.kind.writes = true ∨ b.kind.writes = true)

/-- A data race: conflicting events, one non-atomic, unordered by happens-before. -/
def Race (es : List Event) (i j : Nat) : Prop :=
  ∃ a b, es[i]? = some a ∧ es[j]? = some b ∧ Conflict a b ∧
    (a.order.atomic = false ∨ b.order.atomic = false) ∧ ¬ HB es i j ∧ ¬ HB es j i

end Gabbro.Core.Ref
