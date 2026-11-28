module

public import Core.Ast.LowLevel.Mem.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog

def MemFrame.ioContinuation (frame : MemFrame) : Option Nat :=
  match frame.result with
  | some (.ioNotIsolated handler) => some handler
  | _ => none

def MemFrame.reportIoGroup (frame : MemFrame) (handler : Nat) : Option IommuGroup → MemFrame
  | none => { frame with result := some (.ioNotIsolated handler) }
  | some group => { frame with
      result := some (.ioGroup group.id)
      ioGroups := if group.id ∈ frame.ioGroups then frame.ioGroups else group.id :: frame.ioGroups }

/-- The named unit observes an immutable topology for this loader assignment.
    The context's device grants are checked at the query, and a group enters
    the ledger only when the context holds every peer's capability. -/
def MemFrame.discoverIoGroup (frame : MemFrame) (device : Objekt) (handler : Nat) :
    Option MemFrame := do
  let k ← frame.deviceCatalogue
  let load ← frame.ioLoad
  if k.enthaelt .iommu ∧ device ∈ load.devices ∧ frame.pc < handler then
    some (frame.reportIoGroup handler (load.grantedGroup device))
  else none

theorem MemFrame.discoverIoGroup_exact {frame next : MemFrame} {device : Objekt} {handler : Nat} :
    frame.discoverIoGroup device handler = some next ↔
      ∃ (k : Katalog) (load : IommuLoad), frame.deviceCatalogue = some k ∧ frame.ioLoad = some load ∧
        k.enthaelt .iommu ∧ device ∈ load.devices ∧ frame.pc < handler ∧
        next = frame.reportIoGroup handler (load.grantedGroup device) := by
  constructor
  · intro evaluated
    unfold discoverIoGroup at evaluated
    cases catalogue : frame.deviceCatalogue with
    | none => simp only [catalogue, Option.bind_eq_bind, Option.bind_none] at evaluated; cases evaluated
    | some k =>
      cases grants : frame.ioLoad with
      | none =>
        simp only [catalogue, grants, Option.bind_eq_bind, Option.bind_none, Option.bind_some] at evaluated
        cases evaluated
      | some load =>
        simp only [catalogue, grants, Option.bind_eq_bind, Option.bind_some] at evaluated
        split at evaluated
        · rename_i allowed
          exact ⟨k, load, rfl, rfl, allowed.1, allowed.2.1, allowed.2.2,
            (Option.some.inj evaluated).symm⟩
        · cases evaluated
  · rintro ⟨k, load, catalogue, grants, selected, owned, forward, rfl⟩
    simp only [discoverIoGroup, catalogue, grants, Option.bind_eq_bind, Option.bind_some,
      if_pos (And.intro selected (And.intro owned forward))]

theorem MemFrame.discoverIoGroup_frame {frame next : MemFrame} {device : Objekt} {handler : Nat}
    (evaluated : frame.discoverIoGroup device handler = some next) :
    next.tlb = frame.tlb ∧ next.spaces = frame.spaces ∧ next.verengt = frame.verengt := by
  obtain ⟨_, load, _, _, _, _, _, rfl⟩ := discoverIoGroup_exact.mp evaluated
  cases load.grantedGroup device <;> exact ⟨rfl, rfl, rfl⟩

end Gabbro.Core.Ast.LowLevel
