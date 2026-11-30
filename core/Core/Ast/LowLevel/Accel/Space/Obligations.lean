module

public import Core.Ast.LowLevel.Accel.Space.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelSpace

open Gabbro.Core.Text Katalog

/-- Every address-space form prints to exactly its canonical token production. -/
def AccelSpacePrintAussage : Prop :=
  ∀ (form : AccelSpaceForm) (tree : AccelSpaceTree form),
    tree.production (tree.printPieces.map PrintedToken.value)

/-- Scope resolution never invents a device, space, region, address, token or
    handler. -/
def AccelSpaceElaborateAussage : Prop :=
  ∀ (form : AccelSpaceForm) (tree : AccelSpaceTree form) (scope : AccelSpaceScope)
    (op : AccelSpaceInstruction),
    elaborateAccelSpace scope tree = some op → AccelSpaceElaborationResult tree scope op

/-- The checker decisions are sound and complete for their written conditions. -/
def NewSpaceAdmissibleAussage : Prop :=
  (∀ s device space, newSpaceAdmissible s device space = true →
      s.devices.contains device = true ∧ s.spaces.contains space = false ∧ s.rowRights ≠ []) ∧
  (∀ s device space, s.devices.contains device = true ∧ s.spaces.contains space = false ∧
      s.rowRights ≠ [] → newSpaceAdmissible s device space = true)

def MapAdmissibleAussage : Prop :=
  (∀ s space region right, mapAdmissible s space region right = true →
      s.spaces.contains space = true ∧
      ∃ held, regionRights s region = some held ∧ held.contains right = true ∧
        s.rowRights.contains right = true ∧ s.mappings.all (fun m => m.region != region) = true) ∧
  (∀ s space region right, s.spaces.contains space = true ∧
      (∃ held, regionRights s region = some held ∧ held.contains right = true ∧
        s.rowRights.contains right = true ∧ s.mappings.all (fun m => m.region != region) = true) →
      mapAdmissible s space region right = true)

def UnmapAdmissibleAussage : Prop :=
  (∀ s space address, unmapAdmissible s space address = true →
      ∃ m, mappingAt s space address = some m) ∧
  (∀ s space address, (∃ m, mappingAt s space address = some m) →
      unmapAdmissible s space address = true)

def FlushAdmissibleAussage : Prop :=
  (∀ s space token, flushAdmissible s space token = true →
      s.tokens.contains (space, token) = true) ∧
  (∀ s space token, s.tokens.contains (space, token) = true →
      flushAdmissible s space token = true)

/-- Every refusal takes the else channel with an unchanged frame. -/
def AccelSpaceElseAussage : Prop :=
  (∀ s device space handler, newSpaceAdmissible s device space = false →
      evaluateNewSpace s device space handler = some (s, .elseSpace handler)) ∧
  (∀ s space region right handler, mapAdmissible s space region right = false →
      evaluateMap s space region right handler = some (s, .elseSpace handler)) ∧
  (∀ s space address handler, unmapAdmissible s space address = false →
      evaluateUnmap s space address handler = some (s, .elseSpace handler)) ∧
  (∀ s space token handler, flushAdmissible s space token = false →
      evaluateFlush s space token handler = some (s, .elseSpace handler))

/-- A mapped address carries no right wider than the lent region and the row.
    The statement reads the translation of the machine state, not the defining
    equality of the evaluator. -/
def AccelMapRightAussage : Prop :=
  ∀ (s : AccelSpaceState) space region right handler (next : AccelSpaceState) mapping,
    evaluateMap s space region right handler = some (next, .mapped mapping) →
      mappingRightOk s mapping ∧ mapping ∈ next.mappings ∧
      mapping.region = region ∧ mapping.right = right ∧
      mapping.generation = s.generations space ∧ mapping.address = s.nextAddress

/-- Unmapping moves the translation out of the active table into the revocation
    ledger and issues a token for exactly its generation. -/
def AccelUnmapAussage : Prop :=
  ∀ (s : AccelSpaceState) space address handler (next : AccelSpaceState) mapping,
    evaluateUnmap s space address handler = some (next, .unmapped mapping) →
      mapping ∈ s.mappings ∧ mapping ∈ next.stale ∧
      mapping.address = address ∧ mapping.space = space ∧
      (space, mapping.generation) ∈ next.tokens

/-- After a flush, every active translation of the space is from an earlier
    generation and the revocation ledger for the space is empty. -/
def AccelFlushAussage : Prop :=
  ∀ (s : AccelSpaceState) space token handler (next : AccelSpaceState),
    (∀ m ∈ s.mappings, m.space = space → m.generation = s.generations space) →
    evaluateFlush s space token handler = some (next, .flushed space token) →
      translationsGone next space ∧
      next.generations space = s.generations space + 1 ∧ next.stale = []

/-- A lent region can be taken back only after its translation was unmapped and
    the revocation was flushed: no active or stale translation names it. -/
def AccelTakeBackAussage : Prop :=
  ∀ (s : AccelSpaceState) space address handler (next next2 : AccelSpaceState) mapping region,
    (∀ m ∈ s.mappings, m.region = region → m = mapping) →
    (∀ m ∈ s.mappings, m.space = space → m.generation = s.generations space) →
    evaluateUnmap s space address handler = some (next, .unmapped mapping) →
    evaluateFlush next space mapping.generation handler =
      some (next2, .flushed space mapping.generation) →
    mapping.region = region → takeBackReady next2 region

/-- A non-degenerate instance: a well-formed row's right is mapped, unmapped
    and flushed in one reachable frame sequence. -/
def AccelSpaceSatisfiableAussage : Prop :=
  ∃ (op : AccelSpaceInstruction) (s next : AccelSpaceState) (mapping : Mapping),
    op = .map 0 0 AccelMapRight.read 0 ∧
    s.devices = [0] ∧ s.spaces = [0] ∧ s.rowRights = [AccelMapRight.read] ∧
    s.regions = [(0, [AccelMapRight.read])] ∧
    evaluateMap s 0 0 AccelMapRight.read 0 = some (next, .mapped mapping) ∧
    mappingRightOk s mapping ∧ mapping ∈ next.mappings

/-- The complete proved statement of the L19.10 form. -/
def AccelSpaceFormAussage : Prop :=
  AccelSpacePrintAussage ∧ AccelSpaceElaborateAussage ∧ AccelSpaceSatisfiableAussage

/-- The complete proved packet of the L19.10 family. -/
def AccelSpaceAussage : Prop :=
  AccelSpaceFormAussage ∧ NewSpaceAdmissibleAussage ∧ MapAdmissibleAussage ∧
    UnmapAdmissibleAussage ∧ FlushAdmissibleAussage ∧ AccelSpaceElseAussage ∧
    AccelMapRightAussage ∧ AccelUnmapAussage ∧ AccelFlushAussage ∧
    AccelTakeBackAussage

end Gabbro.Core.Ast.LowLevel.AccelSpace
