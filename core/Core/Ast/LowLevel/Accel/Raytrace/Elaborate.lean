module

public import Core.Ast.LowLevel.Accel.Raytrace.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Raytracing

open Gabbro.Core.Text

/-- The arrival scope resolves families, programs and handlers. The family
    names resolve to AMD (0), Intel (1) or vector (2); the NVIDIA name
    resolves to 3 and is refused by the checker. -/
structure RtScope where
  familyOf : Identifier → Option Nat
  programs : List Identifier := []
  handlers : List Identifier := []

def RtScope.program (scope : RtScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.programs.map Subtype.val)

def RtScope.handler (scope : RtScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.handlers.map Subtype.val)

def elaborateGeomOption (scope : RtScope) : Option Identifier → Option (Option Nat)
  | some name => (scope.program name).map some
  | none => some none

def elaborateGeom (scope : RtScope) (entry : RtGeomEntry) : Option RtGeomSlot := do
  let closest ← elaborateGeomOption scope entry.closest
  let anyHit ← elaborateGeomOption scope entry.anyHit
  let intersect ← elaborateGeomOption scope entry.intersect
  some ⟨entry.kind, closest, anyHit, intersect⟩

def elaborateGeoms : RtScope → List RtGeomEntry → Option (List RtGeomSlot)
  | _, [] => some []
  | scope, entry :: rest => do
      let slot ← elaborateGeom scope entry
      let slots ← elaborateGeoms scope rest
      some (slot :: slots)

/-- The elaborated declaration with resolved slots. -/
structure RtDeclSlots where
  family : Nat
  geoms : List RtGeomSlot
  miss : Nat
  payload : Nat
  attrs : Nat
  maxDepth : Nat
  deriving DecidableEq, Repr

def elaborateRtDecl (scope : RtScope) : RtDeclTree form → Option RtDeclSlots
  | .decl name family geoms miss payload attrs maxDepth => do
      let fam ← scope.familyOf family
      let slots ← elaborateGeoms scope geoms
      let missSlot ← scope.program miss
      let payloadSlot ← scope.program payload
      let attrsSlot ← scope.program attrs
      some ⟨fam, slots, missSlot, payloadSlot, attrsSlot, maxDepth⟩

/-- Scope resolution never invents a family, program or slot. -/
def RtElaborationResult (tree : RtDeclTree form) (scope : RtScope)
    (slots : RtDeclSlots) : Prop :=
  match tree with
  | .decl name family geoms miss payload attrs maxDepth =>
      ∃ fam, scope.familyOf family = some fam ∧ slots.family = fam ∧
        slots.maxDepth = maxDepth

/-- The elaborated operations with resolved slots. Handlers ride along; a
    missing slot or handler refuses elaboration. -/
inductive RtOpInstruction where
  | buildBlas (target source : Nat) (kind : RtGeomKind)
      (compact allowRefit hasOpacity hasDisplacement : Bool) (handler : Nat)
  | buildTlas (target : Nat) (insts : List (Nat × Bool × Nat)) (handler : Nat)
  | refit (target source : Nat) (handler : Nat)
  | trace (pipeline tlas ray payload mask : Nat) (handler : Nat)
  | reorder (keys hits : Nat) (handler : Nat)
  deriving DecidableEq, Repr

def elaborateInstance (scope : RtScope) (instance : RtInstance) :
    Option (Nat × Bool × Nat) := do
  let blas ← scope.program instance.blas
  some (blas, instance.motion, instance.mask)

def elaborateInstances : RtScope → List RtInstance → Option (List (Nat × Bool × Nat))
  | _, [] => some []
  | scope, instance :: rest => do
      let slot ← elaborateInstance scope instance
      let slots ← elaborateInstances scope rest
      some (slot :: slots)

def elaborateRtOp (scope : RtScope) : RtOpTree form → Option RtOpInstruction
  | .buildBlas target source kind compact allowRefit hasOpacity hasDisplacement elseHandler => do
      let t ← scope.program target
      let s ← scope.program source
      let h ← scope.handler elseHandler
      some (.buildBlas t s kind compact allowRefit hasOpacity hasDisplacement h)
  | .buildTlas target instances elseHandler => do
      let t ← scope.program target
      let slots ← elaborateInstances scope instances
      let h ← scope.handler elseHandler
      some (.buildTlas t slots h)
  | .refit target source elseHandler => do
      let t ← scope.program target
      let s ← scope.program source
      let h ← scope.handler elseHandler
      some (.refit t s h)
  | .trace pipeline tlas ray payload mask elseHandler => do
      let p ← scope.program pipeline
      let t ← scope.program tlas
      let r ← scope.program ray
      let pl ← scope.program payload
      let h ← scope.handler elseHandler
      some (.trace p t r pl mask h)
  | .reorder keys hits elseHandler => do
      let k ← scope.program keys
      let hs ← scope.program hits
      let h ← scope.handler elseHandler
      some (.reorder k hs h)

def RtOpElaborationResult (tree : RtOpTree form) (scope : RtScope)
    (op : RtOpInstruction) : Prop :=
  match tree with
  | .buildBlas target source kind compact allowRefit hasOpacity hasDisplacement elseHandler =>
      ∃ t s h, scope.program target = some t ∧ scope.program source = some s ∧
        scope.handler elseHandler = some h ∧
        op = .buildBlas t s kind compact allowRefit hasOpacity hasDisplacement h
  | .buildTlas target instances elseHandler =>
      ∃ t slots h, scope.program target = some t ∧
        elaborateInstances scope instances = some slots ∧
        scope.handler elseHandler = some h ∧ op = .buildTlas t slots h
  | .refit target source elseHandler =>
      ∃ t s h, scope.program target = some t ∧ scope.program source = some s ∧
        scope.handler elseHandler = some h ∧ op = .refit t s h
  | .trace pipeline tlas ray payload mask elseHandler =>
      ∃ p t r pl h, scope.program pipeline = some p ∧ scope.program tlas = some t ∧
        scope.program ray = some r ∧ scope.program payload = some pl ∧
        scope.handler elseHandler = some h ∧ op = .trace p t r pl mask h
  | .reorder keys hits elseHandler =>
      ∃ k hs h, scope.program keys = some k ∧ scope.program hits = some hs ∧
        scope.handler elseHandler = some h ∧ op = .reorder k hs h

end Gabbro.Core.Ast.LowLevel.Raytracing
