module

public import Core.Sicherheit.Base.Impl.System.Group.Memory.Core
public import Core.Sicherheit.Ref.Properties2

/-
  The fourteen memory constructs with a reference counterpart: their step shapes, and the one rule
  per field of `GroupRules`. `letRegion` has no `Ref` step and is silent; the gap is reported to the
  lead. `fence` is a real `Ref.Step.fence` at a location-free event. `lend` reuses the grant step
  (the revoke contract is not in `Ref`) and `takeBack` is a real `Ref.Step.takeBack` that requires
  the high cell to be erased before it is quarantined.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl.Memory

/-- An allocation step. -/
def allocShape : Ref.Step → Prop
  | .alloc .. => True
  | _ => False

/-- A release step. -/
def freeShape : Ref.Step → Prop
  | .free .. => True
  | _ => False

/-- A reading access. -/
def readShape : Ref.Step → Prop
  | .access _ _ ev _ _ => ev.kind = .read
  | _ => False

/-- A writing access. -/
def writeShape : Ref.Step → Prop
  | .access _ _ ev _ _ => ev.kind = .write
  | _ => False

/-- An atomic read-modify-write access. -/
def rmwShape : Ref.Step → Prop
  | .access _ _ ev _ _ => ev.kind = .rmw ∧ ev.order.atomic = true
  | _ => False

/-- An acquiring read. -/
def acquireShape : Ref.Step → Prop
  | .access _ _ ev _ _ => ev.kind = .read ∧ ev.order.acquires = true
  | _ => False

/-- A releasing write. -/
def releaseShape : Ref.Step → Prop
  | .access _ _ ev _ _ => ev.kind = .write ∧ ev.order.releases = true
  | _ => False

/-- A handle transfer. -/
def grantShape : Ref.Step → Prop
  | .grant .. => True
  | _ => False

/-- A quarantine of a region. -/
def quarantineShape : Ref.Step → Prop
  | .quarantine .. => True
  | _ => False

def memLetRegionRule : GroupRule := memRule allocShape regionProp allocErrorKind

def memAllocRegionRule : GroupRule := memRule allocShape regionProp allocErrorKind

def memFreeRegionRule : GroupRule := memRule freeShape regionProp releaseErrorKind

def memLoadRule : GroupRule := memRule readShape accessProp accessErrorKind

def memStoreRule : GroupRule := memRule writeShape accessProp accessErrorKind

def memSwapRule : GroupRule := memRule rmwShape accessProp accessErrorKind

def memCasRule : GroupRule := memRule rmwShape accessProp accessErrorKind

def memFetchAddRule : GroupRule := memRule rmwShape accessProp accessErrorKind

def fenceShape : Ref.Step → Prop
  | .fence .. => True
  | _ => False

/-- A fence needs a context in the running scheduling status. -/
def fenceProp (s : BaseSystem) (step : Ref.Step) : Prop :=
  match step with
  | .fence c _ => s.shared.status c = Ref.Status.running
  | _ => False

def fenceErrorKind : BaseSystem → Ref.Step → ErrorKind := fun _ _ => .accessWithoutHandle

def memFenceRule : GroupRule := memRule fenceShape fenceProp fenceErrorKind

def memConfirmRule : GroupRule := memRule acquireShape accessProp accessErrorKind

def memPublishRule : GroupRule := memRule releaseShape accessProp accessErrorKind

def memGrantRule : GroupRule := memRule grantShape transferProp transferErrorKind

def memLendRule : GroupRule := memRule grantShape transferProp transferErrorKind

def takeBackShape : Ref.Step → Prop
  | .takeBack .. => True
  | _ => False

/-- A take back needs a usable handle and an already erased high cell. -/
def takeBackProp (s : BaseSystem) (step : Ref.Step) : Prop :=
  regionProp s step ∧
    match step with
    | .takeBack _ via =>
        ∀ cell, s.shared.cells via.loc = some cell → 0 < cell.label → s.shared.word via.loc = 0
    | _ => False

def memTakeBackRule : GroupRule := memRule takeBackShape takeBackProp releaseErrorKind

/-- The take-back premise is exactly the reference erasure-order guarantee. -/
theorem takeBack_order (s : BaseSystem) (step : Ref.Step)
    (h : memGuard takeBackShape takeBackProp s step) : Ref.takeBackOrderAt s.toRef step := by
  cases step with
  | takeBack c via =>
      change ∀ cell, s.shared.cells via.loc = some cell → 0 < cell.label → s.shared.word via.loc = 0
      exact h.2.2.2
  | _ =>
      exfalso
      exact h.2.1

/-- A successful fence runs in a context with the running status. -/
theorem fence_active (s : BaseSystem) (step : Ref.Step)
    (h : memGuard fenceShape fenceProp s step) : Ref.activeOnlyAt s.toRef step := by
  cases step with
  | fence c order =>
      change s.shared.status c = Ref.Status.running
      exact h.2.2
  | _ =>
      exfalso
      exact h.2.1

end Gabbro.Core.Base.Impl.Memory
