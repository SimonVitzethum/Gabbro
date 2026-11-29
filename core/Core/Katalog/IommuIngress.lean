module

public import Core.Katalog.Iommu

@[expose] public section

namespace Gabbro.Core.Katalog

/-- Identity of the physical path at the IOMMU input. A PASID is a separate
    part of the transaction supplied by the requester. -/
structure IommuIngress where
  device : Objekt
  requesterId : Nat
  deriving DecidableEq

def IommuPaths.admitsIngress (paths : IommuPaths) (ingress : IommuIngress) : Prop :=
  ∃ identity, paths.requester ingress.device identity ∧ identity.id = ingress.requesterId

inductive IommuTransfer where
  | read (length : Nat)
  | write (payload : List UInt8)
  deriving DecidableEq

inductive IommuByteOperation where
  | read
  | write (value : UInt8)
  deriving DecidableEq

def IommuTransfer.length : IommuTransfer → Nat
  | .read length => length
  | .write payload => payload.length

def IommuByteOperation.right : IommuByteOperation → Speicherdienst
  | .read => .read
  | .write _byte => .write

def IommuTransfer.byte (transfer : IommuTransfer) (index : Nat) : Option IommuByteOperation :=
  match transfer with
  | .read length => if index < length then some .read else none
  | .write payload => payload[index]?.map .write

structure IommuRequest where
  ingress : IommuIngress
  pasid : Option Nat
  address : Nat
  transfer : IommuTransfer
  deriving DecidableEq

def IommuRequest.access (request : IommuRequest) (index : Nat) (op : IommuByteOperation) :
    IommuAccess :=
  ⟨request.ingress.device, ⟨request.ingress.requesterId, request.pasid⟩,
    request.address + index, op.right⟩

/-- The run identifies an occurrence independently of requester tags, which
    hardware may reuse. One transaction may have multiple byte decisions. -/
structure IommuRequestId where
  unit : Nat
  epoch : Nat
  cut : Nat
  position : Nat
  deriving DecidableEq

/-- A completion selects an outstanding occurrence from the transport ledger.
    The completion carries no claimed table generation. -/
inductive IommuActivity where
  | attempt (request : IommuRequest)
  | complete (request : IommuRequestId) (byte : Nat)
  | notify (request : IommuRequestId) (byte core position priority : Nat)
  deriving DecidableEq

structure IommuOffer where
  unit : Nat
  activity : IommuActivity
  deriving DecidableEq

/-- Valid ingress constrains only the physical path. An arbitrary offered
    PASID, address and transfer remain visible to the IOMMU. -/
theorem IommuPaths.admitsIngress_requests (paths : IommuPaths) (ingress : IommuIngress)
    (admitted : paths.admitsIngress ingress) (pasid : Option Nat) (address : Nat)
    (transfer : IommuTransfer) :
    paths.admitsIngress (IommuRequest.mk ingress pasid address transfer).ingress :=
  admitted

end Gabbro.Core.Katalog
