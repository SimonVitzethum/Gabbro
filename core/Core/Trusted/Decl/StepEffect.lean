module

public import Core.Trusted.Machine

/-
  The effect class of a reference step: the classes of effects a program text names, and which class
  a step of machine A belongs to. Split out of `Machine` (the shared vocabulary both base machines
  import through it) so the file stays within the size guard; the names are unchanged.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The classes of effects that the text names. -/
inductive Effect where
  | alloc | free | grant | share | quarantine | revoke | protect | erase | persist | wrap | crypto
  | spawn | join | lock | unlock | send | ask | switchDomain | clock
  /-- A declared clause is checked. -/
  | clause
  /-- A point of an order obligation is marked, or required. -/
  | mark | require
  /-- A context is forced out. -/
  | preempt
  deriving DecidableEq

/-- The effect class of a reference step, if it has one. -/
def Step.effect : Step → Option Effect
  | .alloc .. => some .alloc
  | .allocFresh .. => some .alloc
  | .allocFail .. => some .alloc
  | .free .. => some .free
  | .grant .. => some .grant
  | .share .. => some .share
  | .quarantine .. => some .quarantine
  | .revoke .. => some .revoke
  | .protect .. => some .protect
  | .erase .. => some .erase
  | .persist .. => some .persist
  | .wrap .. => some .wrap
  | .crypto .. => some .crypto
  | .spawn .. => some .spawn
  | .spawnFail .. => some .spawn
  | .join .. => some .join
  | .lockAcquire .. => some .lock
  | .lockWait .. => some .lock
  | .lockRelease .. => some .unlock
  | .send .. => some .send
  | .ask .. => some .ask
  | .switchDomain .. => some .switchDomain
  | .clockRead .. => some .clock
  | .clause .. => some .clause
  | .mark .. => some .mark
  | .require .. => some .require
  | .preempt .. => some .preempt
  | _ => none

end Gabbro.Core.Ref
