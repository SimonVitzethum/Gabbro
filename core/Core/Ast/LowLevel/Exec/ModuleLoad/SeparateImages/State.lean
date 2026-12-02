module

public import Core.Ast.LowLevel.Exec.ModuleLoad.SeparateImages.Syntax
public import Core.Ast.LowLevel.Exec.ModuleLoad.State
public import Core.Ast.LowLevel.Exec.Image.State
public import Core.Ast.LowLevel.Accel.Dispatch.State
public import Core.Ast.LowLevel.Accel.Render.Family
public import Core.Katalog.Rows.CodePublication

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.SeparateImages

open Gabbro.Core.Text
open Gabbro.Core.Ast.LowLevel.ModuleLoad
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Ast.LowLevel.AccelRender
open Gabbro.Core.Katalog

/-- A kernel or function signature as the checker compares it: effects, cost bound, rights,
    memory classes and grid/group sizes. Rule 2 decides `implements` by exact equality of these
    keys; nothing else enters the comparison. -/
structure SepSignature where
  effects : Nat
  cost : Nat
  rights : Nat
  memClass : Nat
  grid : Nat
  group : Nat
  deriving DecidableEq, Repr

/-- One member of an interface or image with its checker-resolved kind and signature. -/
structure SepMemberSig where
  name : Identifier
  kind : SepMemberKind
  sig : SepSignature

/-- A declared interface: a name and its kernel and function members. -/
structure SepInterface where
  name : Identifier
  members : List SepMemberSig

/-- A separate image: its name, format, accelerator families, optional interface and members.
    `regions` is the compiler's record of member code regions; `mmaFormats` are the matrix
    formats the image requires of its families. -/
structure SepImage where
  name : Identifier
  format : SepImageFormat
  families : List RenderFamily
  iface : Option Identifier
  members : List SepMemberSig
  regions : List (Identifier × CodeRegion)
  mmaFormats : List Nat

/-- The matrix formats a family row carries. The documented families carry the formats their
    manuals name; the vendor path carries none, so any image that needs a matrix format is
    refused there. -/
def familyMmaFormats : RenderFamily → List Nat
  | .rdna => [16, 17]
  | .cdna => [16, 17]
  | .xe => [16, 17, 32]
  | .vendor => []

/-- A program of separate images: its interfaces, its images, the item-to-image assignment and
    the default image for items without an indication (the image with the entry). -/
structure SepProgram where
  ifaces : List SepInterface
  images : List SepImage
  assign : List (Identifier × Identifier)
  defaultImage : Identifier

/-- Duplicate-free names as the checker decides them: every name occurs once. This is the
    decidable form of `List.Nodup` the checker runs; structural recursion, no oracle. -/
def nodupVals : List RawText → Bool
  | [] => true
  | v :: vs => !vs.contains v && nodupVals vs

/-- Every item of every image. -/
def SepProgram.allItems (prog : SepProgram) : List Identifier :=
  prog.images.flatMap (fun image => image.members.map (fun member => member.name))

/-- The image an item is assigned to. -/
def SepProgram.imageOf (prog : SepProgram) (item : Identifier) : Option Identifier :=
  (prog.assign.find? (fun entry => entry.1.val == item.val)).map (fun entry => entry.2)

/-- Rule 1, first half: every item belongs to exactly one image. The assignment lists every item
    exactly once, in the order the images declare them. -/
def assignOk (prog : SepProgram) : Bool :=
  nodupVals (prog.allItems.map (fun item => item.val)) && decide (prog.assign.map
    (fun entry => entry.1.val) = prog.allItems.map (fun item => item.val))

/-- Rule 1, second half: a call into another image goes only through its interface. A call
    inside one image is free; a cross-image call needs the callee image's interface, which must
    export the callee. A direct cross-image call is refused. -/
def callAcrossOk (prog : SepProgram) (caller callee : Identifier)
    (viaIface : Option Identifier) : Bool :=
  match prog.imageOf caller, prog.imageOf callee with
  | some callerImage, some calleeImage =>
    if callerImage.val == calleeImage.val then true
    else match viaIface, prog.images.find? (fun image => image.name.val == calleeImage.val) with
      | some ifaceName, some calleeEntry =>
        (calleeEntry.iface.map (fun entry => entry.val) == some ifaceName.val) &&
          (prog.ifaces.any (fun iface =>
            (iface.name.val == ifaceName.val) &&
              iface.members.any (fun member => member.name.val == callee.val)))
      | _, _ => false
  | _, _ => false

/-- Rule 2: `implements I` holds exactly when every member of `I` occurs in the image with the
    same kind and exactly the same signature. -/
def implementsOk (image : SepImage) (iface : SepInterface) : Bool :=
  iface.members.all (fun required =>
    image.members.any (fun member =>
      (member.name.val == required.name.val) &&
        decide (member.kind = required.kind) && decide (member.sig = required.sig)))

/-- Rule 3: one image per family. A hosted or module image carries no family list. An
    accelerator image carries a non-empty list of documented families, and every matrix format
    it requires is carried by every one of its families. A family without a target-table row
    (the vendor path) and an unsupported format are both refused. -/
def familiesOk (image : SepImage) : Bool :=
  match image.format with
  | .elf => image.families.isEmpty
  | .modul => image.families.isEmpty
  | .accel =>
    (!image.families.isEmpty) && image.families.all (fun family => family.documented) &&
      image.mmaFormats.all (fun required =>
        image.families.all (fun family => (familyMmaFormats family).contains required))

/-- Rule 4: `load module bytes as I for F into gs`. The load takes only an image of family `F`:
    the family is documented and provides the declared interface, the bytes pass the format and
    descriptor check against `I`, every writable alias has been revoked first, the code is
    published executable-only, and the target space is the device address space. -/
def loadForOk (exec : ExecutableState) (row : CodePublicationRow)
    (provided : List (RenderFamily × Identifier)) (space : AddressSpace)
    (region : CodeRegion) (image : ModuleImage) (declared : Identifier)
    (family : RenderFamily) : Bool :=
  family.documented &&
    provided.any (fun entry => decide (entry.1 = family) && entry.2.val == declared.val) &&
    image.formatOk region && (image.descriptor.val == declared.val) &&
    decide (exec.writableAlias region = none) && row.executeOnly &&
    decide (space = .ioVirtual)

/-- Rule 5, first half: `k.shade` extracts the kernel member of the handle's interface. The
    extracted value is typed as accelerator code of exactly that kernel signature. -/
def extractSig (ifaces : List SepInterface) (ifaceName member : Identifier) :
    Option SepSignature :=
  (ifaces.find? (fun iface => iface.name.val == ifaceName.val)).bind (fun iface =>
    (iface.members.find? (fun entry =>
      entry.name.val == member.val && decide (entry.kind = .kernel))).map (fun entry => entry.sig))

def extractOk (ifaces : List SepInterface) (ifaceName member : Identifier) : Bool :=
  (extractSig ifaces ifaceName member).isSome

/-- One resolved code slot: the dispatch index, its origin (no module for an image record, the
    module id for a loaded module), its region, its kernel identity and its signature. -/
structure SepSlot where
  code : Nat
  origin : Option Nat
  region : CodeRegion
  kernel : Nat
  sig : SepSignature

/-- A slot of a loaded module is live exactly when its module has not been retired. A slot of
    the image record is always live. -/
def slotLive (slot : SepSlot) (retired : List Nat) : Bool :=
  match slot.origin with
  | none => true
  | some mod => !retired.contains mod

def slotOf (slots : List SepSlot) (code : Nat) : Option SepSlot :=
  slots.find? (fun slot => slot.code == code)

def argSigOf (argSigs : List (Nat × SepSignature)) (args : Nat) : Option SepSignature :=
  match argSigs.find? (fun entry => entry.1 == args) with
  | none => none
  | some entry => some entry.2

/-- Rule 5, second half: a dispatch takes only code and an argument record of the same kernel
    signature. The packet is admitted by the shared dispatch machine, the resolved slot carries
    the dispatched kernel, the argument record carries the slot's signature, the slot is live,
    and its region has no writable alias left. Code from `image.kernel(...)` and from a loaded
    module is interchangeable at the same signature: only the slot's kernel, signature, region
    and liveness enter the decision, never its origin. -/
def sepDispatchChecks (dispatch : AccelDispatchState) (slots : List SepSlot)
    (argSigs : List (Nat × SepSignature)) (exec : ExecutableState) (retired : List Nat)
    (device code args : Nat) : Bool :=
  dispatchAdmissible dispatch device code args &&
    match slotOf slots code, argSigOf argSigs args with
    | some slot, some asig =>
      match dispatch.codes[code]?, dispatch.argumentRecords[args]? with
      | some codeValue, some argsValue =>
        (slot.kernel == codeValue.kernel) && (codeValue.kernel == argsValue.kernel) &&
          decide (asig = slot.sig) && slotLive slot retired &&
          decide (exec.writableAlias slot.region = none)
      | _, _ => false
    | _, _ => false

/-- One outstanding dispatch of old code: the device it runs on, the owning module and the
    fence value that retires it. `update` and `unload` wait until none of the module is left. -/
structure SepPending where
  device : Nat
  mod : Nat
  fence : Nat
  deriving DecidableEq, Repr

/-- Rule 6: `update` and `unload` wait until every dispatch with old code has reached its fence.
    Handles are back, no outstanding dispatch of the module is outstanding, and the grace period is complete;
    only then follow unmap and the flush of the device translation caches. Otherwise the update
    stays on `else kept` and the unload on `else busy`. -/
def retireReady (modules : ModuleState) (mod : Nat) (pending : List SepPending) : Bool :=
  modules.canRetire mod && pending.all (fun entry => entry.mod != mod)

/-- Update gate: retirement is ready, the new bytes pass the format and descriptor check, the row
    republishes executable-only, and the resolved slot carries the new region and is live. -/
def updateOk (modules : ModuleState) (mod : Nat) (pending : List SepPending)
    (region : CodeRegion) (image : ModuleImage) (declared : Identifier)
    (row : CodePublicationRow) (slot : SepSlot) (retired : List Nat) : Bool :=
  retireReady modules mod pending && (image.formatOk region &&
    image.descriptor.val == declared.val) && row.executeOnly &&
    decide (slot.origin = some mod) && decide (slot.region = region) &&
    slotLive slot retired

end Gabbro.Core.Ast.LowLevel.SeparateImages
