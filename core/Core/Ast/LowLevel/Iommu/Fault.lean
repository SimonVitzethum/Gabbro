module

public import Core.Ast.LowLevel.Iommu.Attachment

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog

/-- A table walk retains the route and exact entry used to authorize the byte. -/
structure IoTranslation where
  binding : IoAttachment
  entry : Seiteneintrag
  physical : Nat

/-- A fault reports the failed translation's architectural result. Requester
    blocking includes a requester whose PASID or device differs from its binding. -/
def MemFrame.translateIoAccess (frame : MemFrame) (z : ZielDaten) (access : IommuAccess) :
    Except IommuFaultReason IoTranslation := do
  let some binding := frame.ioRoute access.requester | .error .blockedRequester
  if access.device ∉ binding.group.devices then .error .blockedRequester else
  let some root := frame.ioSpaces[binding.domain]? | .error .missingRoot
  let some entry := root.abbildung (access.address / z.seitengranule) | .error .absent
  let physical := entry.frame * z.seitengranule + access.address % z.seitengranule
  if 2 ^ z.physicalBits ≤ physical then .error .address
  else if access.right = .execute ∨ access.right ∉ entry.rights then .error .rights
  else .ok ⟨binding, entry, physical⟩

def MemFrame.checkIoAccess (frame : MemFrame) (z : ZielDaten) (access : IommuAccess) :
    Except IommuFaultReason (Nat × Nat) :=
  (frame.translateIoAccess z access).map fun translation =>
    (translation.physical, translation.entry.generation)

theorem MemFrame.checkIoAccess_mapped {frame : MemFrame} {z : ZielDaten} {access : IommuAccess}
    {binding : IoAttachment} {root : Adressraum} {entry : Seiteneintrag}
    (route : frame.ioRoute access.requester = some binding) (device : access.device ∈ binding.group.devices)
    (table : frame.ioSpaces[binding.domain]? = some root)
    (lookup : root.abbildung (access.address / z.seitengranule) = some entry)
    (address : entry.frame * z.seitengranule + access.address % z.seitengranule < 2 ^ z.physicalBits)
    (data : access.right ≠ .execute) (allowed : access.right ∈ entry.rights) :
    frame.checkIoAccess z access =
      .ok (entry.frame * z.seitengranule + access.address % z.seitengranule, entry.generation) := by
  have noBlock : ¬ access.device ∉ binding.group.devices := fun denied => denied device
  have noDenial : ¬ (access.right = .execute ∨ access.right ∉ entry.rights) :=
    fun denied => denied.elim data (fun deniedRight => deniedRight allowed)
  simp only [checkIoAccess, translateIoAccess, route, if_neg noBlock, table, lookup,
    if_neg (Nat.not_le.mpr address), if_neg noDenial, Except.map]

def MemFrame.declareDmaFaultEntry (frame : MemFrame) (body : Nat) : Option MemFrame := do
  let k ← frame.deviceCatalogue
  let _load ← frame.ioLoad
  if k.enthaelt .iommu ∧ frame.ioFaultEntry = none ∧ frame.pc < body then
    some { frame with ioFaultEntry := some body, result := some (.ioFaultDeclared body) }
  else none

theorem MemFrame.declareDmaFaultEntry_exact {frame next : MemFrame} {body : Nat} :
    frame.declareDmaFaultEntry body = some next ↔
      ∃ (k : Katalog) (load : IommuLoad), frame.deviceCatalogue = some k ∧ frame.ioLoad = some load ∧
        k.enthaelt .iommu ∧ frame.ioFaultEntry = none ∧ frame.pc < body ∧
        next = { frame with ioFaultEntry := some body, result := some (.ioFaultDeclared body) } := by
  unfold declareDmaFaultEntry
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨k, catalogue, load, grants, evaluated⟩
    split at evaluated
    · rename_i ready
      exact ⟨k, load, catalogue, grants, ready.1, ready.2.1, ready.2.2,
        (Option.some.inj evaluated).symm⟩
    · cases evaluated
  · rintro ⟨k, load, catalogue, grants, selected, vacant, forward, rfl⟩
    exact ⟨k, catalogue, load, grants, if_pos ⟨selected, vacant, forward⟩⟩

theorem MemFrame.declareDmaFaultEntry_frame {frame next : MemFrame} {body : Nat}
    (evaluated : frame.declareDmaFaultEntry body = some next) :
    next.tlb = frame.tlb ∧ next.spaces = frame.spaces ∧ next.verengt = frame.verengt := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := declareDmaFaultEntry_exact.mp evaluated
  exact ⟨rfl, rfl, rfl⟩

end Gabbro.Core.Ast.LowLevel
