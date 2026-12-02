module

public import Core.Ast.LowLevel.Exec.ModuleLoad.SeparateImages.State
public import Core.Ast.LowLevel.Accel.Dispatch.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.SeparateImages

open Gabbro.Core.Text
open Gabbro.Core.Ast.LowLevel.ModuleLoad
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Ast.LowLevel.AccelRender
open Gabbro.Core.Katalog

/-- Observable outcome of a separate-image step. Every refusal carries its explicit channel;
    no step halts the program. -/
inductive SepOutcome where
  | loaded
  | malformed
  | dispatched
  | elseLaunch
  | fenceAdvanced
  | elseCompletion
  | graceBegan
  | released
  | quiesced
  | unloaded
  | busy
  | updated
  | kept
  deriving DecidableEq, Repr

/-- The combined machine of separate images: loaded modules with their code authority, the
    shared accelerator dispatch queue, the published executable code, the resolved code slots,
    the argument signatures, the loaded images with their regions, outstanding dispatches of
    old code, retired modules and flushed code regions. Dispatches run on the shared dispatch
    machine; there is no second machine. -/
structure SepMachine where
  modules : ModuleState
  dispatch : AccelDispatchState
  exec : ExecutableState
  slots : List SepSlot
  argSigs : List (Nat × SepSignature)
  loaded : List (Nat × CodeRegion × ModuleImage)
  pending : List SepPending
  retired : List Nat
  flushed : List CodeRegion

/-- One step of a run: loads, dispatches with their fence, fence observations, grace progress,
    and retirement. -/
inductive SepStep where
  | load (mod : Nat) (region : CodeRegion) (image : ModuleImage) (declared : Identifier)
      (family : RenderFamily) (space : AddressSpace)
      (provided : List (RenderFamily × Identifier)) (row : CodePublicationRow)
      (cores : Identifier) (slot : SepSlot)
  | dispatch (device code args fence : Nat)
  | fenceDone (device : Nat)
  | beginGrace (mod cores : Nat)
  | release (mod : Nat)
  | quiesce (mod core : Nat)
  | unload (mod : Nat)
  | update (mod : Nat) (region : CodeRegion) (image : ModuleImage) (declared : Identifier)
      (row : CodePublicationRow) (cores : Identifier) (slot : SepSlot)

/-- One step of the combined machine. Loads publish through the executable state after
    revoking every writable alias; dispatches run on the shared queue and record their fence;
    a completed fence retires the outstanding dispatches it covers; retirement needs
    `retireReady`, then unmaps, flushes and removes the old slots. Every refusal leaves the
    machine unchanged. -/
def sepStep (m : SepMachine) : SepStep → Option (SepMachine × SepOutcome)
  | .load mod region image declared family space provided row cores slot =>
    if !loadForOk m.exec row provided space region image declared family then
      some (m, .malformed)
    else if !(decide (mod = m.modules.nextId) && decide (slot.origin = some mod) &&
        decide (slot.region = region) && slotLive slot m.retired) then
      some (m, .malformed)
    else
      let revoked := m.exec.revokeAliases region
      match m.modules.loadModule region declared image true with
      | .malformed => some (m, .malformed)
      | .loaded mods _ =>
        match revoked.makeExecutable (.produced (.loadedModule declared) region) row cores with
        | .published authority publication =>
          some ({ m with
            modules := mods
            exec := revoked.commit (.published authority publication)
            slots := slot :: m.slots
            loaded := (mod, region, image) :: m.loaded }, .loaded)
        | _ => some (m, .malformed)
  | .dispatch device code args fence =>
    match slotOf m.slots code with
    | none => some (m, .elseLaunch)
    | some slot =>
      if sepDispatchChecks m.dispatch m.slots m.argSigs m.exec m.retired
          device code args then
        match evaluateLaunch m.dispatch device code args fence 0 with
        | none => none
        | some (dispatch', _) =>
          let pending' := match slot.origin with
            | none => m.pending
            | some mod => ⟨device, mod, fence⟩ :: m.pending
          some ({ m with
            dispatch := dispatch'
            pending := pending' }, .dispatched)
      else some (m, .elseLaunch)
  | .fenceDone device =>
    match evaluateCompletion m.dispatch device 0 with
    | none => none
    | some (dispatch', .completed entry) =>
      some ({ m with
        dispatch := dispatch'
        pending := m.pending.filter (fun p => !(p.device == entry.device &&
          decide (p.fence ≤ entry.fence))) }, .fenceAdvanced)
    | some (dispatch', _) => some ({ m with dispatch := dispatch' }, .elseCompletion)
  | .beginGrace mod cores =>
    some ({ m with modules := m.modules.beginGrace mod cores }, .graceBegan)
  | .release mod =>
    some ({ m with
      modules :=
        { m.modules with
          outstanding := m.modules.outstanding.filter
            (fun handle => handle.module != mod) } }, .released)
  | .quiesce mod core =>
    some ({ m with modules := m.modules.passQuiescent mod core }, .quiesced)
  | .unload mod =>
    if !retireReady m.modules mod m.pending then some (m, .busy)
    else match m.modules.unloadModule mod with
      | .unloaded mods =>
        let region := ((m.loaded.find? (fun entry => entry.1 == mod)).map
          (fun entry => entry.2.1)).getD ⟨0, 0⟩
        some ({ m with
          modules := mods
          slots := m.slots.filter (fun slot => slot.origin != some mod)
          loaded := m.loaded.filter (fun entry => entry.1 != mod)
          retired := mod :: m.retired
          flushed := region :: m.flushed }, .unloaded)
      | .busy => some (m, .busy)
  | .update mod region image declared row cores slot =>
    if !updateOk m.modules mod m.pending region image declared row slot m.retired then
      some (m, .kept)
    else
      let revoked := m.exec.revokeAliases region
      match m.modules.updateModule mod region declared image true true with
      | .kept => some (m, .kept)
      | .updated mods _ =>
        match revoked.makeExecutable (.produced (.loadedModule declared) region) row cores with
        | .published authority publication =>
          some ({ m with
            modules := mods
            exec := revoked.commit (.published authority publication)
            slots := slot :: m.slots.filter (fun old => old.code != slot.code)
            loaded := (mod, region, image) ::
              m.loaded.filter (fun entry => entry.1 != mod)
            flushed := region :: m.flushed }, .updated)
        | _ => some (m, .kept)

/-- A run is a fold of steps; refusal channels keep the machine and the run continues. -/
def runSteps : SepMachine → List SepStep → Option SepMachine
  | m, [] => some m
  | m, step :: rest =>
    match sepStep m step with
    | none => none
    | some (m', _) => runSteps m' rest

/-- Elaboration of the fixed family names: the two catalogue families resolve to their
    documented rows; every other name is refused, so a family without a target-table row never
    reaches the checker. -/
def elabFamilyNameString : RawText → Option RenderFamily
  | ['a', 'm', 'd', '_', 'r', 'd', 'n', 'a', '3'] => some .rdna
  | ['i', 'n', 't', 'e', 'l', '_', 'x', 'e', '2'] => some .xe
  | _ => none

def elabFamilyName (name : Identifier) : Option RenderFamily :=
  elabFamilyNameString name.val

/-- Elaboration of a member tree against the signature table of declared kernels and functions.
    The kind and name come from the source tree; the signature comes from the table, never from
    the tree. An undeclared member is refused. -/
def elaborateSeparateMember (sigs : List (Identifier × SepSignature)) :
    SepMemberTree → Option SepMemberSig
  | .member kind name =>
    (sigs.find? (fun entry => entry.1.val == name.val)).map (fun entry =>
      ⟨name, kind, entry.2⟩)

/-- The empty machine: nothing loaded, published, dispatched or retired. -/
def sepInitial : SepMachine :=
  ⟨⟨[], [], [], [], 0⟩, default, ⟨[], [], []⟩, [], [], [], [], [], []⟩

/-- A genuine load or update: the bytes pass the format and descriptor check and the family is
    documented. Genuineness of the bytes beyond the checked format (a hash, a signature, an
    attestation) is program logic and is not checked here. -/
def GenuineStep : SepStep → Prop
  | .load _ region image declared family space provided _ _ _ =>
    image.formatOk region = true ∧ image.descriptor.val = declared.val ∧
      family.documented = true ∧
      (provided.any (fun entry => decide (entry.1 = family) &&
        entry.2.val == declared.val)) = true ∧
      space = .ioVirtual
  | .update _ region image declared _ _ _ =>
    image.formatOk region = true ∧ image.descriptor.val = declared.val
  | _ => True

def GenuineTrace (steps : List SepStep) : Prop :=
  ∀ step ∈ steps, GenuineStep step

/-- The composition invariant: every loaded module is published executable, no code slot has a
    writable alias left, and no slot names a retired module. -/
def machineChecks (m : SepMachine) : Prop :=
  (∀ mod region image, (mod, region, image) ∈ m.loaded →
    ∃ auth, auth ∈ m.exec.authorities ∧ auth.region = region ∧ auth.executable = true) ∧
  (∀ slot ∈ m.slots, m.exec.writableAlias slot.region = none) ∧
  (∀ mod ∈ m.retired, ∀ slot ∈ m.slots, slot.origin ≠ some mod) ∧
  (∀ mod region image, (mod, region, image) ∈ m.loaded →
    image.formatOk region = true)

end Gabbro.Core.Ast.LowLevel.SeparateImages
