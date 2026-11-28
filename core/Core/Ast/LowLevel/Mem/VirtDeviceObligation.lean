module

public import Core.Ast.LowLevel.Mem.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- L15.8 depends on L16. Instantiate these observations from the concrete L16 machine:
    discovery must account for every requester identity and peer path of the group;
    attachment must consume that group and give it one domain and one VM owner.
    The authorization observation resolves a byte, its right and its generation in the
    attached domain. A retiring translation can authorize an in-flight access only while
    the loan and its reservation still cover it. The commit observation must be the
    actual DMA graph effect. Keep assignment and ownership through ATS/IOTLB invalidation
    and drain. A late PRI answer must not restore a revoked generation. Then register
    the form with a reachable attached-group case and a refusal case. -/
def AssignVmDeviceAussage
    (dmaCapable : Endpunkt → Prop)
    (assign : MemState → Kontext → Nat → Endpunkt → MemState → Prop)
    (assigned : MemState → Endpunkt → Option (Kontext × Nat))
    (isolationGroup : MemState → Endpunkt → Option Nat)
    (attachedDomain : MemState → Nat → Option Nat)
    (domainOwner : MemState → Nat → Option (Kontext × Nat))
    (authorized : MemState → Nat → Nat → Speicherdienst → Nat → Nat → Prop)
    (commit : MemState → Endpunkt → Nat → Speicherdienst → Nat → Nat → Prop) : Prop :=
  (∀ before c vm device after,
    assign before c vm device after → dmaCapable device →
    assigned after device = some (c, vm) ∧
    ∃ group domain, isolationGroup before device = some group ∧
      isolationGroup after device = some group ∧ attachedDomain before group = some domain ∧
      attachedDomain after group = some domain ∧ domainOwner after domain = some (c, vm)) ∧
  (∀ s c vm device address right physical generation,
    assigned s device = some (c, vm) → commit s device address right physical generation →
    ∃ group domain, isolationGroup s device = some group ∧
      attachedDomain s group = some domain ∧ domainOwner s domain = some (c, vm) ∧
      authorized s domain address right physical generation)

end Gabbro.Core.Ast.LowLevel
