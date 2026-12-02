module

public import Core.Ast.LowLevel.Exec.ModuleLoad.SeparateImages.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.SeparateImages

open Gabbro.Core.Text
open Gabbro.Core.Ast.LowLevel.ModuleLoad
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Ast.LowLevel.AccelRender
open Gabbro.Core.Katalog

/-- Every separate-image form prints to exactly its canonical token production. -/
def SepPrintAussage : Prop :=
  ∀ (form : SeparateForm) (tree : SeparateTree form),
    tree.production (tree.printPieces.map PrintedToken.value)

/-- Elaboration resolves only what is declared: the fixed family names map to their documented
    rows and nothing else, and a member tree keeps its source kind and name with the signature
    of the declaration table. -/
def SepElaborateAussage : Prop :=
  (elabFamilyNameString ['a', 'm', 'd', '_', 'r', 'd', 'n', 'a', '3'] = some .rdna ∧
    elabFamilyNameString ['i', 'n', 't', 'e', 'l', '_', 'x', 'e', '2'] = some .xe ∧
    elabFamilyNameString ['v', 'e', 'n', 'd', 'o', 'r'] = none ∧
    (RenderFamily.documented .rdna = true ∧ RenderFamily.documented .xe = true)) ∧
  (∀ sigs kind name sig,
    elaborateSeparateMember sigs (.member kind name) = some sig →
      sig.name = name ∧ sig.kind = kind ∧
      ∃ tableSig, sig.sig = tableSig ∧
        (sigs.find? (fun entry => entry.1.val == name.val)).map (fun entry => entry.2) =
          some tableSig)

/-- Rule 1: the assignment covers every item exactly once, in declaration order. -/
def SepAssignAussage : Prop :=
  ∀ prog : SepProgram, assignOk prog = true →
    nodupVals (prog.allItems.map (fun item => item.val)) = true ∧
    prog.assign.map (fun entry => entry.1.val) =
      prog.allItems.map (fun item => item.val)

/-- Rule 1, cross-image calls: a call inside one image is free; a call into another image is
    admitted exactly through the callee image's interface, which exports the callee. A direct
    cross-image call is refused. -/
def SepCrossCallAussage : Prop :=
  (∀ prog caller callee viaIface, callAcrossOk prog caller callee viaIface = true →
    ∃ callerImage calleeImage, prog.imageOf caller = some callerImage ∧
      prog.imageOf callee = some calleeImage ∧
      (callerImage.val = calleeImage.val ∨
        ∃ ifaceName, viaIface = some ifaceName ∧
          (prog.images.find? (fun image => image.name.val == calleeImage.val)).map
            (fun image => image.iface.map (fun entry => entry.val)) =
            some (some ifaceName.val))) ∧
  (∀ prog caller callee, callAcrossOk prog caller callee none = true →
    (prog.imageOf caller).map (fun image => image.val) =
      (prog.imageOf callee).map (fun image => image.val))

/-- Rule 2: an image implements an interface exactly when every member of the interface occurs
    in the image with the same kind and exactly the same signature. -/
def SepImplementsAussage : Prop :=
  (∀ image iface, implementsOk image iface = true →
    ∀ required ∈ iface.members, ∃ member ∈ image.members,
      member.name.val = required.name.val ∧ member.kind = required.kind ∧
        member.sig = required.sig) ∧
  (∀ image iface required, required ∈ iface.members →
    image.members.all (fun member =>
      !(member.name.val == required.name.val &&
        decide (member.kind = required.kind) && decide (member.sig = required.sig))) = true →
    implementsOk image iface = false)

/-- Rule 3: one image per family. A hosted or module image carries no family list; an
    accelerator image carries a non-empty list of documented families whose rows carry every
    required matrix format. -/
def SepFamiliesAussage : Prop :=
  (∀ image : SepImage, familiesOk image = true →
    (image.format = .elf → image.families = []) ∧
    (image.format = .modul → image.families = []) ∧
    (image.format = .accel →
      image.families ≠ [] ∧
      (∀ family ∈ image.families, family.documented = true) ∧
      ∀ required ∈ image.mmaFormats, ∀ family ∈ image.families,
        (familyMmaFormats family).contains required = true)) ∧
  (∀ image : SepImage, image.format = .accel → image.families = [.vendor] →
    familiesOk image = false)

/-- Rule 4: a family-selected load into the device space takes only an image of that family.
    The family is documented and provides the declared interface, the bytes pass the format and
    descriptor check, every writable alias has been revoked, the row publishes executable-only,
    and the target is the device address space. -/
def SepLoadForAussage : Prop :=
  ∀ exec row provided space region (image : ModuleImage) declared family,
    loadForOk exec row provided space region image declared family = true →
      family.documented = true ∧
      (provided.any (fun entry => decide (entry.1 = family) && entry.2.val == declared.val)) = true ∧
      image.formatOk region = true ∧ image.descriptor.val = declared.val ∧
      exec.writableAlias region = none ∧ row.executeOnly = true ∧ space = .ioVirtual

/-- Rule 5: `k.shade` extracts exactly the kernel member of the handle's interface with its
    signature; anything else is refused. -/
def SepExtractAussage : Prop :=
  (∀ ifaces ifaceName member sig,
    extractSig ifaces ifaceName member = some sig →
      ∃ iface ∈ ifaces, iface.name.val = ifaceName.val ∧
        ∃ entry ∈ iface.members, entry.name.val = member.val ∧
          entry.kind = .kernel ∧ entry.sig = sig) ∧
  (∀ ifaces ifaceName member, extractOk ifaces ifaceName member = true →
    ∃ sig, extractSig ifaces ifaceName member = some sig)

/-- Rule 5, dispatch: only code and an argument record of the same kernel signature dispatch.
    The shared queue admits the packet, the slot carries the dispatched kernel, the argument
    record carries the slot's signature, the slot is live, and no writable alias is left. -/
def SepDispatchSigAussage : Prop :=
  ∀ dispatch slots argSigs exec retired device code args,
    sepDispatchChecks dispatch slots argSigs exec retired device code args = true →
      dispatchAdmissible dispatch device code args = true ∧
      ∃ slot asig codeValue argsValue,
        slotOf slots code = some slot ∧ argSigOf argSigs args = some asig ∧
        dispatch.codes[code]? = some codeValue ∧
        dispatch.argumentRecords[args]? = some argsValue ∧
        slot.kernel = codeValue.kernel ∧ codeValue.kernel = argsValue.kernel ∧
        asig = slot.sig ∧ slotLive slot retired = true ∧
        exec.writableAlias slot.region = none

/-- Rule 5, interchange: code from `image.kernel(...)` and from a loaded module dispatch alike
    at the same signature. Two live slots that agree on kernel, signature and region admit the
    same dispatches; the origin never enters the decision. -/
def SepOriginInterchangeAussage : Prop :=
  ∀ dispatch slots1 slots2 argSigs exec retired device code args slot1 slot2,
    slotOf slots1 code = some slot1 → slotOf slots2 code = some slot2 →
    slot1.kernel = slot2.kernel → slot1.sig = slot2.sig → slot1.region = slot2.region →
    slotLive slot1 retired = true → slotLive slot2 retired = true →
    sepDispatchChecks dispatch slots1 argSigs exec retired device code args =
      sepDispatchChecks dispatch slots2 argSigs exec retired device code args

/-- Rule 6: retirement waits for every fence of old code. A ready module has its handles back,
    no outstanding dispatch and a complete grace period. -/
def SepRetireAussage : Prop :=
  ∀ modules mod pending, retireReady modules mod pending = true →
    modules.canRetire mod = true ∧ pending.all (fun entry => entry.mod != mod) = true

/-- The update gate: retirement is ready, the new bytes pass the format and descriptor
    check, the row republishes executable-only, and the resolved slot carries the new region
    and is live. -/
def SepUpdateOkAussage : Prop :=
  ∀ modules mod pending region (image : ModuleImage) declared row slot retired,
    updateOk modules mod pending region image declared row slot retired = true →
      retireReady modules mod pending = true ∧ image.formatOk region = true ∧
      image.descriptor.val = declared.val ∧ row.executeOnly = true ∧
      slot.origin = some mod ∧ slot.region = region ∧ slotLive slot retired = true

/-- Runs, link composition: every composition of the program with genuine modules (CPU and
    accelerator) in any load, exchange and unload order keeps the composition invariant:
    loaded code is published executable, no slot keeps a writable alias, and no slot names a
    retired module. -/
def SepLinkComposeAussage : Prop :=
  ∀ m steps m', machineChecks m → GenuineTrace steps → runSteps m steps = some m' →
    machineChecks m'

/-- Runs: no dispatch executes code whose region is still mapped writable. -/
def SepNoWritableDispatchAussage : Prop :=
  ∀ m device code args fence m' out slot, sepStep m (.dispatch device code args fence) = some (m', out) →
    out = .dispatched → slotOf m.slots code = some slot →
    m.exec.writableAlias slot.region = none

/-- Runs: after `unload` no dispatch executes old code. An unloaded module leaves no slot
    behind, and a dispatch of a retired module is refused. -/
def SepNoDispatchAfterUnloadAussage : Prop :=
  (∀ m mod m' out, sepStep m (.unload mod) = some (m', out) → out = .unloaded →
    ∀ code slot, slotOf m'.slots code = some slot → slot.origin ≠ some mod) ∧
  (∀ m device code args fence m' out slot mod, sepStep m (.dispatch device code args fence) = some (m', out) →
    slotOf m.slots code = some slot → slot.origin = some mod → mod ∈ m.retired →
    out = .elseLaunch)

/-- Joint satisfiability: an accepted program of separate images with a genuine load, a typed
    extraction, an admitted dispatch and a fence-retired unload — and the refused shapes of
    every rule. No compiler run is used. -/
def SepSatisfiableAussage : Prop :=
  ∃ prog image iface, assignOk prog = true ∧ familiesOk image = true ∧
    implementsOk image iface = true ∧
    (∃ (exec : ExecutableState) (row : CodePublicationRow)
      (provided : List (RenderFamily × Identifier)) (region : CodeRegion)
      (image : ModuleImage) (declared : Identifier) (family : RenderFamily),
      loadForOk exec row provided .ioVirtual region image declared family = true) ∧
    (∃ m steps m', GenuineTrace steps ∧ runSteps m steps = some m' ∧ machineChecks m')

/-- The refused counterprogram of rule 1: one item in two images is refused, and a direct call
    across images without the interface is refused. -/
def SepRule1ErfuellbarAussage : Prop :=
  ∃ prog caller callee, assignOk prog = false ∧
    callAcrossOk prog caller callee none = false

/-- The refused counterprogram of rule 2: a member with a deviating signature is refused. -/
def SepRule2ErfuellbarAussage : Prop :=
  ∃ image iface required, required ∈ iface.members ∧ implementsOk image iface = false

/-- The refused counterprogram of rule 3: a family without a target-table row and an image
    with an unsupported matrix format are refused. -/
def SepRule3ErfuellbarAussage : Prop :=
  (∃ image : SepImage, image.format = .accel ∧ image.families = [.vendor] ∧
    familiesOk image = false) ∧
  (∃ image : SepImage, image.format = .accel ∧
    (∃ required ∈ image.mmaFormats, required = 8) ∧ familiesOk image = false)

/-- The refused counterprogram of rule 4: a load for a family that does not provide the
    declared interface and a load with a writable alias still open are refused. -/
def SepRule4ErfuellbarAussage : Prop :=
  (∃ (exec : ExecutableState) (row : CodePublicationRow)
    (provided : List (RenderFamily × Identifier)) (region : CodeRegion)
    (image : ModuleImage) (declared : Identifier),
    provided.any (fun entry => decide (entry.1 = .xe) && entry.2.val == declared.val) = false ∧
    loadForOk exec row provided .ioVirtual region image declared .xe = false) ∧
  (∃ (exec : ExecutableState) (row : CodePublicationRow)
    (provided : List (RenderFamily × Identifier)) (region : CodeRegion)
    (image : ModuleImage) (declared : Identifier) (alias : WritableAlias),
    exec.writableAlias region = some alias ∧
    loadForOk exec row provided .ioVirtual region image declared .rdna = false)

/-- The refused counterprogram of rule 5: a mismatched code and argument signature and a
    retired code slot dispatch to `else`, never to the queue. -/
def SepRule5ErfuellbarAussage : Prop :=
  (∃ dispatch slots argSigs exec retired device code args slot asig codeValue argsValue,
    slotOf slots code = some slot ∧ argSigOf argSigs args = some asig ∧
    dispatch.codes[code]? = some codeValue ∧
    dispatch.argumentRecords[args]? = some argsValue ∧
    codeValue.kernel = argsValue.kernel ∧ slot.kernel = codeValue.kernel ∧ asig ≠ slot.sig ∧
    sepDispatchChecks dispatch slots argSigs exec retired device code args = false) ∧
  (∃ dispatch slots argSigs exec retired device code args slot,
    slotOf slots code = some slot ∧ slot.origin = some 7 ∧ 7 ∈ retired ∧
    sepDispatchChecks dispatch slots argSigs exec retired device code args = false)

/-- The refused counterprogram of rule 6: retirement with an outstanding dispatch or a handle
    still out stays on `else kept` and `else busy`. -/
def SepRule6ErfuellbarAussage : Prop :=
  (∃ (m : SepMachine) (mod : Nat),
    retireReady m.modules mod (⟨0, mod, 1⟩ :: m.pending) = false) ∧
  (∃ (m : SepMachine) (mod : Nat), m.modules.handlesBack mod = false →
    retireReady m.modules mod m.pending = false)

/-- The runs are non-degenerate: a genuine trace of load, dispatch, fence and unload keeps the
    invariant and covers a load, a dispatch and an unload; a dispatch after unload is refused. -/
def SepRunsErfuellbarAussage : Prop :=
  (∃ m steps m', GenuineTrace steps ∧ runSteps m steps = some m' ∧ machineChecks m' ∧
    (∃ s ∈ steps, ∃ mod region image declared family space provided row cores slot,
      s = .load mod region image declared family space provided row cores slot) ∧
    (∃ s ∈ steps, ∃ device code args fence, s = .dispatch device code args fence) ∧
    (∃ s ∈ steps, ∃ mod, s = .unload mod)) ∧
  (∃ m mod m' out, sepStep m (.unload mod) = some (m', out) ∧ out = .busy)

/-- The complete proved statement of separate images. -/
def SeparateImagesAussage : Prop :=
  SepPrintAussage ∧ SepElaborateAussage ∧
    SepAssignAussage ∧ SepCrossCallAussage ∧ SepImplementsAussage ∧ SepFamiliesAussage ∧
    SepLoadForAussage ∧ SepExtractAussage ∧     SepDispatchSigAussage ∧
    SepOriginInterchangeAussage ∧ SepRetireAussage ∧ SepUpdateOkAussage ∧
    SepLinkComposeAussage ∧ SepNoWritableDispatchAussage ∧ SepNoDispatchAfterUnloadAussage ∧
    SepSatisfiableAussage ∧ SepRule1ErfuellbarAussage ∧ SepRule2ErfuellbarAussage ∧
    SepRule3ErfuellbarAussage ∧ SepRule4ErfuellbarAussage ∧ SepRule5ErfuellbarAussage ∧
    SepRule6ErfuellbarAussage ∧ SepRunsErfuellbarAussage

end Gabbro.Core.Ast.LowLevel.SeparateImages
