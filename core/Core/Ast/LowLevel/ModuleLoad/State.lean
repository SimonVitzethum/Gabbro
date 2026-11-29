module

public import Core.Ast.LowLevel.ModuleLoad.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.ModuleLoad

open Gabbro.Core.Text

/-- A code region of the running image: a start and a size. Relocations are checked against the
    size; no integer is ever turned into a pointer by the program. -/
structure CodeRegion where
  base : Nat
  size : Nat
  deriving DecidableEq

/-- The outside datum of a module: its bytes, the interface its descriptor names, its relocation
    offsets and the exported entries. Genuineness is program logic and is not a field here. -/
structure ModuleImage where
  bytes : List UInt8
  descriptor : Identifier
  relocations : List Nat
  entries : List Identifier

/-- The format check is the only check the language performs on load. -/
def ModuleImage.formatOk (region : CodeRegion) (image : ModuleImage) : Bool :=
  !image.bytes.isEmpty && image.relocations.all (fun offset => offset < region.size) &&
    (image.entries.map (fun entry => entry.val)).eraseDups.length == image.entries.length

/-- Publication of a code value: every writable alias has been revoked before the region becomes
    read-only executable. `executeOnly` is set when the selected row offers it. -/
structure CodeAuthority where
  region : CodeRegion
  executable : Bool
  executeOnly : Bool
  deriving DecidableEq

/-- The revocation produced by unmap and flush (§4.3) before a region is reused. -/
structure CodeRevocation where
  region : CodeRegion
  flushed : Bool
  deriving DecidableEq

/-- One linear handle per exported entry. The handle is an object identity, never an address. -/
structure ModuleHandle where
  id : Nat
  entry : Identifier
  module : Nat

structure LoadedModule where
  id : Nat
  image : ModuleImage
  authority : CodeAuthority
  handles : List ModuleHandle

/-- A grace period records the cores that have passed a quiescent point. It is complete only when
    every core has done so exactly once. -/
structure GracePeriod where
  module : Nat
  coreCount : Nat
  quiescent : List Nat
  deriving DecidableEq

def GracePeriod.complete (grace : GracePeriod) : Bool :=
  decide grace.quiescent.Nodup && grace.quiescent.length == grace.coreCount &&
    grace.quiescent.all (fun core => core < grace.coreCount)

/-- Run-time state of all loaded modules. `outstanding` holds every handle that has been handed
    out; a module can be unloaded or updated only after all of them are back. -/
structure ModuleState where
  modules : List LoadedModule
  outstanding : List ModuleHandle
  grace : List GracePeriod
  revoked : List CodeRevocation
  nextId : Nat

def ModuleState.module (s : ModuleState) (id : Nat) : Option LoadedModule :=
  s.modules.find? (fun entry => entry.id == id)

def ModuleState.graceFor (s : ModuleState) (id : Nat) : Option GracePeriod :=
  s.grace.find? (fun entry => entry.module == id)

def ModuleState.handlesBack (s : ModuleState) (id : Nat) : Bool :=
  !s.outstanding.any (fun handle => handle.module == id)

def ModuleState.canRetire (s : ModuleState) (id : Nat) : Bool :=
  (s.module id).isSome && s.handlesBack id &&
    Option.getD ((s.graceFor id).map GracePeriod.complete) false

/-- A core passes a quiescent point; an unknown or repeated arrival changes nothing. -/
def ModuleState.passQuiescent (s : ModuleState) (id core : Nat) : ModuleState :=
  match s.graceFor id with
  | none => s
  | some grace =>
    if core < grace.coreCount && core ∉ grace.quiescent then
      { s with grace := s.grace.map (fun g =>
          if g.module == id then { g with quiescent := g.quiescent ++ [core] } else g) }
    else s

/-- Begin a grace period for a module whose handles are all back. -/
def ModuleState.beginGrace (s : ModuleState) (id cores : Nat) : ModuleState :=
  if (s.module id).isSome && s.handlesBack id && (s.graceFor id).isNone then
    { s with grace := s.grace ++ [⟨id, cores, []⟩] }
  else s

def handlesFor (entries : List Identifier) (id first : Nat) : List ModuleHandle :=
  match entries with
  | [] => []
  | entry :: rest => ⟨first, entry, id⟩ :: handlesFor rest id (first + 1)
termination_by entries.length

def ModuleImage.newHandles (image : ModuleImage) (id first : Nat) : List ModuleHandle :=
  handlesFor image.entries id first

def ModuleState.publish (s : ModuleState) (region : CodeRegion) (image : ModuleImage)
    (executeOnly : Bool) : ModuleState × List ModuleHandle :=
  let id := s.nextId
  let handles := image.newHandles id (id + 1)
  let loaded : LoadedModule := ⟨id, image, ⟨region, true, executeOnly⟩, handles⟩
  let successor : ModuleState := { s with
    modules := s.modules ++ [loaded]
    outstanding := s.outstanding ++ handles
    nextId := id + image.entries.length + 1 }
  (successor, handles)

inductive LoadOutcome where
  | loaded (state : ModuleState) (handles : List ModuleHandle)
  | malformed

/-- Load checks only the outside datum: format, relocations and the declared interface. Success
    publishes the code and hands out one linear handle per exported entry. -/
def ModuleState.loadModule (region : CodeRegion) (declared : Identifier) (image : ModuleImage)
    (executeOnly : Bool) (s : ModuleState) : LoadOutcome :=
  if image.formatOk region && image.descriptor.val == declared.val then
    let next := s.publish region image executeOnly
    .loaded next.1 next.2
  else .malformed

inductive UnloadOutcome where
  | unloaded (state : ModuleState)
  | busy

/-- Unload requires every handle back and a completed grace period. The revocation is recorded in
    the successor state before the module disappears, so the region is not reused unflushed. -/
def ModuleState.unloadModule (s : ModuleState) (id : Nat) : UnloadOutcome :=
  match s.module id with
  | none => .busy
  | some loaded =>
    if s.canRetire id then
      let revoked : CodeRevocation := ⟨loaded.authority.region, true⟩
      let successor : ModuleState := { s with
        modules := s.modules.filter (fun entry => entry.id != id)
        grace := s.grace.filter (fun entry => entry.module != id)
        revoked := revoked :: s.revoked }
      .unloaded successor
    else .busy

/-- A fresh arrangement keeps the exported entries and is published like a load. -/
def ModuleImage.rearrange (image : ModuleImage) (seed : Nat) : ModuleImage :=
  { image with relocations := image.relocations.map (fun offset => (offset + seed) % (image.relocations.length + 1)) }

inductive UpdateOutcome where
  | updated (state : ModuleState) (handles : List ModuleHandle)
  | kept

/-- Live update: handles back and a completed grace period, then the new code and its handles in a
    single successor state. Every failure, including a refused migration, keeps the old module. -/
def ModuleState.updateModule (s : ModuleState) (id : Nat) (region : CodeRegion)
    (declared : Identifier) (image : ModuleImage) (migrateOK executeOnly : Bool) : UpdateOutcome :=
  match s.module id with
  | none => .kept
  | some old =>
    if s.canRetire id && image.formatOk region && image.descriptor.val == declared.val && migrateOK then
      let retired : CodeRevocation := ⟨old.authority.region, true⟩
      let first := s.nextId
      let handles := image.newHandles id first
      let newest : LoadedModule := ⟨id, image, ⟨region, true, executeOnly⟩, handles⟩
      let successor : ModuleState := { s with
        modules := (s.modules.filter (fun entry => entry.id != id)) ++ [newest]
        grace := s.grace.filter (fun entry => entry.module != id)
        outstanding := (s.outstanding.filter (fun handle => handle.module != id)) ++ handles
        revoked := retired :: s.revoked
        nextId := first + image.entries.length }
      .updated successor handles
    else .kept

inductive RerandomizeOutcome where
  | randomized (state : ModuleState)
  | busy

/-- Re-randomisation is the same replacement with an identity migration. A bounded or timed context
    is refused by the checker (`canSwitch = false`), and a thread that misses its safe point leaves the
    state on `busy`. -/
def ModuleState.rerandomizeCode (s : ModuleState) (region : CodeRegion) (seed : Nat)
    (freshSeed canSwitch executeOnly : Bool) : RerandomizeOutcome :=
  if !freshSeed || !canSwitch then .busy
  else
    let own := s.modules.filter (fun entry => entry.authority.region == region)
    if own.isEmpty then .busy
    else
      let arranged := own.map fun entry =>
        { entry with
          image := entry.image.rearrange seed
          authority := ⟨region, true, executeOnly⟩ }
      let retired := own.map fun entry => ⟨entry.authority.region, true⟩
      let successor : ModuleState := { s with
        modules := (s.modules.filter (fun entry => entry.authority.region != region)) ++ arranged
        revoked := retired ++ s.revoked }
      .randomized successor

end Gabbro.Core.Ast.LowLevel.ModuleLoad
