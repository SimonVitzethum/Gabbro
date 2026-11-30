module

public import Core.Trusted.Proofs.System.Group.External.CommonExt1

/-
  Device register accesses. A device handle is a `Ref.Cap` whose location is the device id and whose
  allocation is live; a read needs any usable handle, a write needs the write right. The rule always
  uses an atomic order. A past non-atomic event of another context at any register makes the access
  racy and therefore an error, so the racy-non-atomic error of §3.5 is explicit. The device register
  itself is a gap field of `Shared`: `Ref` records memory accesses but has no device event, which is
  reported to the lead. The fallible read has an else channel that changes no state.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- A past non-atomic event of another context makes a device access racy. -/
def racyPast (s : BaseSystem) (c : Ref.Ctx) : Prop :=
  ∃ ev ∈ s.shared.events, ev.ctx ≠ c ∧ ev.order.atomic = false

/-- A usable device handle with a non-empty allocation of device kind. -/
def devCap (s : BaseSystem) (c : Ref.Ctx) (dev : Nat) : Prop :=
  ∃ cap : Ref.Cap, cap.loc = dev ∧ Ref.Usable s.toRef c cap ∧
    ∃ cell, s.shared.cells dev = some cell ∧ 0 < cell.size ∧ cell.kind = .device

/-- A usable device handle with the write right, to an allocation of device kind. -/
def devCapWrite (s : BaseSystem) (c : Ref.Ctx) (dev : Nat) : Prop :=
  ∃ cap : Ref.Cap, cap.loc = dev ∧ cap.write = true ∧ Ref.Usable s.toRef c cap ∧
    ∃ cell, s.shared.cells dev = some cell ∧ 0 < cell.size ∧ cell.kind = .device

/-- The event of an access to one device register. -/
def devEvent (c : Ref.Ctx) (dev : Nat) (value : Nat) (kind : Ref.AccessKind) : Ref.Event :=
  { ctx := c, kind := kind, loc := dev, order := .sc, value := value, rf := none }

/-- The precondition of a device read: no racing past event and a usable handle. -/
def deviceReadOk (s : BaseSystem) (c : Ref.Ctx) (dev : Nat) : Prop :=
  ¬ racyPast s c ∧ devCap s c dev

/-- Read a device register, with the racy and missing-handle error steps. -/
def deviceReadRuleAt (c : Ref.Ctx) : GroupRule := fun s e t =>
  (∃ (dev : Nat) (cap : Ref.Cap),
      deviceReadOk s c dev ∧ cap.loc = dev ∧ Ref.Usable s.toRef c cap ∧
      e = some (BaseEvent.ref (Ref.Step.access c cap (devEvent c dev (s.shared.devices dev) .read) none 0)) ∧
      t = s.applyStep (Ref.Step.access c cap (devEvent c dev (s.shared.devices dev) .read) none 0))
  ∨ (racyPast s c ∧ e = some (BaseEvent.error ErrorKind.racyNonAtomicAccess) ∧ t = s)
  ∨ (¬ racyPast s c ∧ ¬ (∃ dev, devCap s c dev) ∧
      e = some (BaseEvent.error ErrorKind.accessWithoutHandle) ∧ t = s)

/-- The device read rule lifted to act in any context. -/
def deviceReadRule : GroupRule := inAnyContext deviceReadRuleAt

/-- Fill only the deviceRead field of a group rule record. -/
def deviceReadRules (r : GroupRules) : GroupRules := { r with deviceRead := deviceReadRule }

/-- The precondition of a device write: no racing past event and a writable handle. -/
def deviceWriteOk (s : BaseSystem) (c : Ref.Ctx) (dev : Nat) : Prop :=
  ¬ racyPast s c ∧ devCapWrite s c dev

/-- Write a device register; the register value is a gap field of `Shared`. -/
def deviceWriteRuleAt (c : Ref.Ctx) : GroupRule := fun s e t =>
  (∃ (dev value : Nat) (cap : Ref.Cap),
      deviceWriteOk s c dev ∧ cap.loc = dev ∧ cap.write = true ∧ Ref.Usable s.toRef c cap ∧
      e = some (BaseEvent.ref (Ref.Step.access c cap (devEvent c dev value .write) none 0)) ∧
      t = { s.applyStep (Ref.Step.access c cap (devEvent c dev value .write) none 0) with
            shared := { (s.applyStep (Ref.Step.access c cap (devEvent c dev value .write) none 0)).shared with
              devices := Ref.upd s.shared.devices dev value } })
  ∨ (racyPast s c ∧ e = some (BaseEvent.error ErrorKind.racyNonAtomicAccess) ∧ t = s)
  ∨ (¬ racyPast s c ∧ ¬ (∃ dev, devCapWrite s c dev) ∧
      e = some (BaseEvent.error ErrorKind.accessWithoutHandle) ∧ t = s)

/-- The device write rule lifted to act in any context. -/
def deviceWriteRule : GroupRule := inAnyContext deviceWriteRuleAt

/-- Fill only the deviceWrite field of a group rule record. -/
def deviceWriteRules (r : GroupRules) : GroupRules := { r with deviceWrite := deviceWriteRule }

/-- A fallible device read either delivers a value, continues on its else channel, or errs. The else
    channel removes no state and emits no event, so it hides no effect from `Ref`. -/
def deviceFallibleReadRuleAt (c : Ref.Ctx) : GroupRule := fun s e t =>
  (∃ (dev : Nat) (cap : Ref.Cap),
      deviceReadOk s c dev ∧ cap.loc = dev ∧ Ref.Usable s.toRef c cap ∧
      e = some (BaseEvent.ref (Ref.Step.access c cap (devEvent c dev (s.shared.devices dev) .read) none 0)) ∧
      t = s.applyStep (Ref.Step.access c cap (devEvent c dev (s.shared.devices dev) .read) none 0))
  ∨ (∃ dev, deviceReadOk s c dev ∧ e = none ∧ t = s)
  ∨ (racyPast s c ∧ e = some (BaseEvent.error ErrorKind.racyNonAtomicAccess) ∧ t = s)
  ∨ (¬ racyPast s c ∧ ¬ (∃ dev, devCap s c dev) ∧
      e = some (BaseEvent.error ErrorKind.accessWithoutHandle) ∧ t = s)

/-- The fallible device read rule lifted to act in any context. -/
def deviceFallibleReadRule : GroupRule := inAnyContext deviceFallibleReadRuleAt

/-- Fill only the deviceFallibleRead field of a group rule record. -/
def deviceFallibleReadRules (r : GroupRules) : GroupRules :=
  { r with deviceFallibleRead := deviceFallibleReadRule }

end Gabbro.Core.Base.Impl
