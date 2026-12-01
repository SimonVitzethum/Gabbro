module

public import Core.Ast.LowLevel.Accel.Raytrace.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Raytracing

open Gabbro.Core.Text

/-- The arrival scope resolves families, hit bodies and handlers. The family
    names resolve to AMD (0), Intel (1) or vector (2); the NVIDIA name
    resolves to 3 and is refused by the checker. Hit program names resolve to
    their kernel bodies; operation names resolve to slots. Payload,
    attribute and depth surface fields are binders of the declaration: the
    checker derives the payload discipline and the depth bound from the
    bodies and the held regions, never from those fields. -/
structure RtScope where
  familyOf : Identifier → Option Nat
  bodies : List (Identifier × List RtGuardedOp) := []
  slots : List Identifier := []
  handlers : List Identifier := []

def RtScope.body (scope : RtScope) (name : Identifier) :
    Option (List RtGuardedOp) :=
  match scope.bodies.find? (fun entry => decide (entry.1 = name)) with
  | some (_, body) => some body
  | none => none

def RtScope.program (scope : RtScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.slots.map Subtype.val)

def RtScope.handler (scope : RtScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.handlers.map Subtype.val)

def elaborateGeomOption (scope : RtScope) :
    Option Identifier → Option (Option (List RtGuardedOp))
  | some name => (scope.body name).map some
  | none => some none

def elaborateGeom (scope : RtScope) (entry : RtGeomEntry) :
    Option RtGeomDecl := do
  let closest ← elaborateGeomOption scope entry.closest
  let anyHit ← elaborateGeomOption scope entry.anyHit
  let intersect ← elaborateGeomOption scope entry.intersect
  some ⟨entry.kind, closest, anyHit, intersect⟩

def elaborateGeoms : RtScope → List RtGeomEntry → Option (List RtGeomDecl)
  | _, [] => some []
  | scope, entry :: rest => do
      let decl ← elaborateGeom scope entry
      let decls ← elaborateGeoms scope rest
      some (decl :: decls)

/-- The elaborated declaration with resolved bodies. -/
structure RtDeclSlots where
  family : Nat
  geoms : List RtGeomDecl
  missBody : List RtGuardedOp

def elaborateRtDecl (scope : RtScope) : RtDeclTree form → Option RtDeclSlots
  | .decl _ family geoms miss _ _ _ => do
      let fam ← scope.familyOf family
      let decls ← elaborateGeoms scope geoms
      let missBody ← scope.body miss
      some ⟨fam, decls, missBody⟩

/-- Scope resolution never invents a family, a hit body or a geometry: the
    elaborated bodies are exactly the bodies the scope binds. -/
def RtElaborationResult (tree : RtDeclTree form) (scope : RtScope)
    (slots : RtDeclSlots) : Prop :=
  match tree with
  | .decl _ family geoms miss _ _ _ =>
      ∃ fam missBody, scope.familyOf family = some fam ∧
        scope.body miss = some missBody ∧ slots.family = fam ∧
        slots.missBody = missBody ∧
        elaborateGeoms scope geoms = some slots.geoms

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

def elaborateInstance (scope : RtScope) (inst : RtInstance) :
    Option (Nat × Bool × Nat) := do
  let blas ← scope.program inst.blas
  some (blas, inst.motion, inst.mask)

def elaborateInstances : RtScope → List RtInstance → Option (List (Nat × Bool × Nat))
  | _, [] => some []
  | scope, inst :: rest => do
      let slot ← elaborateInstance scope inst
      let slots ← elaborateInstances scope rest
      some (slot :: slots)

def elaborateRtOp (scope : RtScope) : RtOpTree form → Option RtOpInstruction
  | .buildBlas target source kind compact allowRefit hasOpacity hasDisplacement elseHandler => do
      let t ← scope.program target
      let s ← scope.program source
      let h ← scope.handler elseHandler
      some (.buildBlas t s kind compact allowRefit hasOpacity hasDisplacement h)
  | .buildTlas target insts elseHandler => do
      let t ← scope.program target
      let slots ← elaborateInstances scope insts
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
  | .buildTlas target insts elseHandler =>
      ∃ t slots h, scope.program target = some t ∧
        elaborateInstances scope insts = some slots ∧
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
