module

@[expose] public section

namespace Gabbro.Core.Base

/-- The device access shapes of `LowLevel.DeviceSyntax.Source`: a read, a fallible read with an
    else channel, a write, a phase transition, an answer consumption and the plain read that is
    refused at elaboration. -/
inductive BDeviceForm where
  | read
  | fallibleRead
  | write
  | transition
  | consume
  | plainRead
  deriving DecidableEq, Repr

/-- The durability steps of `Katalog.Dauerhaft.PersistEreignis`: a write, a flushed range, a
    durable write, a discarded write, a drain fence and a crash. -/
inductive BDurabilityStep where
  | write
  | flush
  | durable
  | discard
  | fence
  | crash
  deriving DecidableEq, Repr

/-- The privilege of an execution state or entry, corresponding to `ExecPrivilege`. -/
inductive BPrivilege where
  | machine
  | hypervisor
  | kernel
  | user
  deriving DecidableEq, Repr

/-- A checked protection right of a mapped space, corresponding to `Speicherdienst`. -/
inductive BRight where
  | read
  | write
  | execute
  deriving DecidableEq, Repr

/-- The special-unit cell kinds of the accelerator inventory: matrix, ray tracing, grid, group
    and lane cells. -/
inductive BSpecialCell where
  | matrix
  | rayTracing
  | grid
  | group
  | lane
  deriving DecidableEq, Repr

end Gabbro.Core.Base
