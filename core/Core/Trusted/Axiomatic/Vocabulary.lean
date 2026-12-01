module

public import Core.Trusted.Event

/-
  Machine B, the axiomatic base machine. A run is not a sequence of states: it is a finite set of
  events related by program order and synchronisation, and every guarantee is a statement about that
  event graph. This file fixes the events. It shares with machine A only the access event of
  `Event`; everything else is written here independently. Nothing is computed, decided or executed.
  All numbers are natural numbers; all collections are finite lists or relations on naturals.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A handle: the authority over the allocation at `base` of one generation. `rights` is a bit set of
    further rights beyond `write`. -/
structure Handle where
  base : Loc
  gen : Nat
  write : Bool
  rights : Nat
  deriving DecidableEq

/-- What kind of storage an allocation provides. -/
inductive CellKind where
  | data
  | key
  | nonce
  | device
  deriving DecidableEq

/-- A message to or from the outside, with the security label of its data. -/
structure Message where
  qid : Nat
  label : Nat
  payload : Nat
  deriving DecidableEq

/-- One event of a run. `auth` names the event (an index in the run) of the answer that authorises an
    effect; `dur` is the duration charged to the domain of the acting context. -/
inductive Ev where
  /-- A cell `[base, base + size)` of generation `gen` is created for `owner`, with a label, a kind and
      (for keys) a purpose. The acting context receives the full handle. -/
  | alloc (c : Ctx) (base size gen owner label : Nat) (kind : CellKind) (purpose dur : Nat)
  /-- The cell of the handle ends its life. -/
  | free (c : Ctx) (h : Handle) (dur : Nat)
  /-- A memory access through a handle. -/
  | access (h : Handle) (e : Event) (auth : Option Nat) (dur : Nat)
  /-- A send to a party that may read data up to `channel`; `released` marks a declared release. -/
  | send (c : Ctx) (m : Message) (channel : Nat) (released : Bool) (auth : Option Nat)
  /-- A message arrives from the outside. -/
  | recv (c : Ctx) (m : Message)
  /-- The handle moves from `c` to `d`. -/
  | grant (c d : Ctx) (h : Handle) (auth : Option Nat)
  /-- The cell of the handle is quarantined: no further use. -/
  | quarantine (c : Ctx) (h : Handle)
  /-- A context ends. -/
  | endCtx (c : Ctx)
  /-- A context creates the context `c'` in domain `d`. -/
  | spawn (c c' d : Nat)
  /-- A context waits for the end of `c'`. -/
  | join (c c' : Ctx)
  /-- A context changes its domain. -/
  | switchDomain (c : Ctx) (d : Nat)
  /-- A clock reading. -/
  | clockRead (c : Ctx) (observed : Nat)
  /-- A cryptographic operation with a key handle, an optional nonce (its cell and the value read from it),
      a purpose, and the answer that chose its algorithm, if any. -/
  | crypto (c : Ctx) (key : Handle) (nonce : Option (Loc × Nat)) (purpose : Nat) (algoFrom : Option Nat) (dur : Nat)
  /-- A key is wrapped into the cell at `dest`. -/
  | wrap (c : Ctx) (key : Handle) (dest : Loc)
  /-- A lock is acquired at a declared rank. -/
  | lockAcquire (c : Ctx) (l rank : Nat)
  /-- A lock is released. -/
  | lockRelease (c : Ctx) (l : Nat)
  /-- A question is registered with the outside. -/
  | ask (c : Ctx) (qid : Nat)
  /-- The phase of a device changes. -/
  | devicePhase (c : Ctx) (dev phase : Nat)
  /-- A context is suspended. -/
  | suspend (c : Ctx)
  /-- A context is resumed on a core. -/
  | resume (c : Ctx) (core : Nat)
  /-- The core of a context is stopped. -/
  | stopCore (c : Ctx) (core : Nat)
  /-- The current contents of the handle's cell become durable. -/
  | persist (c : Ctx) (h : Handle)
  /-- A crash: volatile contents are lost. -/
  | crash
  /-- A comparison of two cells at a fixed, value-independent duration. -/
  | ctEq (c : Ctx) (a b : Loc) (dur : Nat)
  /-- A context passes the barrier of its group in round `round`. -/
  | barrier (c : Ctx) (grp round : Nat)
  /-- The rights of a handle shrink to `rights`. -/
  | protect (c : Ctx) (h : Handle) (rights : Nat)
  /-- A state is declared as a jump target. -/
  | declare (c : Ctx) (s : Nat)
  /-- A jump to a declared state. -/
  | jump (c : Ctx) (s : Nat)
  /-- A memory fence. -/
  | fence (c : Ctx) (order : Order)
  /-- A lent handle is revoked. -/
  | revoke (c : Ctx) (h : Handle)
  /-- The contents of the handle's cell are erased to zero. -/
  | erase (c : Ctx) (h : Handle)
  /-- A handle is taken back: its cell is erased first and quarantined with it. -/
  | takeBack (c : Ctx) (h : Handle)
  /-- A context arrives at the barrier of its group in round `round`. -/
  | arrive (c : Ctx) (grp round : Nat)

/-- The context that acts in an event; a crash acts in no context and is attributed to context zero. -/
def Ev.ctx : Ev → Ctx
  | .alloc c .. => c
  | .free c .. => c
  | .access _ e .. => e.ctx
  | .send c .. => c
  | .recv c .. => c
  | .grant c .. => c
  | .quarantine c .. => c
  | .endCtx c => c
  | .spawn c .. => c
  | .join c .. => c
  | .switchDomain c .. => c
  | .clockRead c .. => c
  | .crypto c .. => c
  | .wrap c .. => c
  | .lockAcquire c .. => c
  | .lockRelease c .. => c
  | .ask c .. => c
  | .devicePhase c .. => c
  | .suspend c => c
  | .resume c .. => c
  | .stopCore c .. => c
  | .persist c .. => c
  | .protect c .. => c
  | .crash => 0
  | .ctEq c .. => c
  | .barrier c .. => c
  | .declare c .. => c
  | .jump c .. => c
  | .fence c .. => c
  | .revoke c .. => c
  | .erase c .. => c
  | .takeBack c .. => c
  | .arrive c .. => c

/-- The duration an event charges to its context's domain; events without a duration charge nothing. -/
def Ev.duration : Ev → Nat
  | .alloc _ _ _ _ _ _ _ _ d => d
  | .free _ _ d => d
  | .access _ _ _ d => d
  | .crypto _ _ _ _ _ d => d
  | .ctEq _ _ _ d => d
  | _ => 0

end Gabbro.Core.Axiomatic
