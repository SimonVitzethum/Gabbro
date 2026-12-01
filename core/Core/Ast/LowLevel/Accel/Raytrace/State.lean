module

public import Core.Ast.LowLevel.Accel.Raytrace.Body
public import Core.Ast.LowLevel.Accel.Dispatch.State
public import Core.Ast.LowLevel.Accel.Memory

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Raytracing

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.AccelDispatch

/-- Family identities selected by a raytracing declaration. AMD Ray
    Accelerators and the Intel RTU have catalogue rows; `rtVectorFamily`
    runs the same cells as ordinary vector code; `rtNvidiaFamily` (NVIDIA
    RT-Cores) is refused as an accelerator selection and needs the vendor
    component as an environment row. -/
def rtAmdFamily : Nat := 0
def rtIntelFamily : Nat := 1
def rtVectorFamily : Nat := 2
def rtNvidiaFamily : Nat := 3

/-- One geometry row with resolved hit bodies. `closest` may write the
    payload, `anyHit` only reads it, and `intersect` produces the hit with
    its attributes. Bodies are kernel bodies, never slot numbers: every fact
    the checker decides is computed from them. -/
structure RtGeomDecl where
  kind : RtGeomKind
  closest : Option (List RtGuardedOp)
  anyHit : Option (List RtGuardedOp)
  intersect : Option (List RtGuardedOp)

/-- A hit program matches its geometry: triangles and curves use the closed
    tests and take no intersection body; spheres and custom primitives
    require one. A closest-hit body is always required. -/
def hitKindOk (decl : RtGeomDecl) : Bool :=
  match decl.kind with
  | .triangle => decl.intersect.isNone && decl.closest.isSome
  | .sphere => decl.intersect.isSome && decl.closest.isSome
  | .curve => decl.intersect.isNone && decl.closest.isSome
  | .custom => decl.intersect.isSome && decl.closest.isSome

theorem hitKindOk_triangle (closest anyHit intersect : Option (List RtGuardedOp)) :
    hitKindOk ⟨.triangle, closest, anyHit, intersect⟩ = true ↔
      (intersect : Option (List RtGuardedOp)) = none ∧
        (closest : Option (List RtGuardedOp)).isSome = true := by
  cases closest <;> cases intersect <;>
    simp only [hitKindOk, Option.isNone_some, Option.isNone_none,
      Option.isSome_some, Option.isSome_none, Bool.and_eq_true,
      Bool.true_and, Bool.false_and, reduceCtorEq, false_and, true_and,
      eq_self_iff_true]

theorem hitKindOk_sphere (closest anyHit intersect : Option (List RtGuardedOp)) :
    hitKindOk ⟨.sphere, closest, anyHit, intersect⟩ = true ↔
      (intersect : Option (List RtGuardedOp)).isSome = true ∧
        (closest : Option (List RtGuardedOp)).isSome = true := by
  cases closest <;> cases intersect <;>
    simp only [hitKindOk, Option.isNone_some, Option.isNone_none,
      Option.isSome_some, Option.isSome_none, Bool.and_eq_true,
      Bool.true_and, Bool.false_and, reduceCtorEq, false_and, true_and,
      eq_self_iff_true]

theorem hitKindOk_curve (closest anyHit intersect : Option (List RtGuardedOp)) :
    hitKindOk ⟨.curve, closest, anyHit, intersect⟩ = true ↔
      (intersect : Option (List RtGuardedOp)) = none ∧
        (closest : Option (List RtGuardedOp)).isSome = true := by
  cases closest <;> cases intersect <;>
    simp only [hitKindOk, Option.isNone_some, Option.isNone_none,
      Option.isSome_some, Option.isSome_none, Bool.and_eq_true,
      Bool.true_and, Bool.false_and, reduceCtorEq, false_and, true_and,
      eq_self_iff_true]

theorem hitKindOk_custom (closest anyHit intersect : Option (List RtGuardedOp)) :
    hitKindOk ⟨.custom, closest, anyHit, intersect⟩ = true ↔
      (intersect : Option (List RtGuardedOp)).isSome = true ∧
        (closest : Option (List RtGuardedOp)).isSome = true := by
  cases closest <;> cases intersect <;>
    simp only [hitKindOk, Option.isNone_some, Option.isNone_none,
      Option.isSome_some, Option.isSome_none, Bool.and_eq_true,
      Bool.true_and, Bool.false_and, reduceCtorEq, false_and, true_and,
      eq_self_iff_true]

def geomsOk : List RtGeomDecl → Bool
  | [] => true
  | decl :: rest => hitKindOk decl && geomsOk rest

theorem geomsOk_iff (geoms : List RtGeomDecl) :
    geomsOk geoms = true ↔ ∀ decl ∈ geoms, hitKindOk decl = true := by
  induction geoms with
  | nil =>
      constructor
      · intro _ decl hmem
        exact (List.not_mem_nil hmem).elim
      · intro _
        rfl
  | cons decl rest ih =>
      simp only [geomsOk, Bool.and_eq_true, ih, List.mem_cons,
        forall_eq_or_imp]

/-- The payload discipline derived from the bodies: every present
    closest-hit body writes the payload and releases it before the next
    bounce; any-hit and intersect bodies never write, and any-hit bodies
    never trace. -/
def geomPayloadOk (decl : RtGeomDecl) : Bool :=
  (match decl.closest with
    | none => true
    | some body => bodyWritesPayload body && bodyReleasesPayload body) &&
  (match decl.anyHit with
    | none => true
    | some body =>
        !(bodyWritesPayload body) && decide (bodyTraceCalls body = 0)) &&
  (match decl.intersect with
    | none => true
    | some body => !(bodyWritesPayload body))

def geomsPayloadOk : List RtGeomDecl → Bool
  | [] => true
  | decl :: rest => geomPayloadOk decl && geomsPayloadOk rest

theorem geomsPayloadOk_iff (geoms : List RtGeomDecl) :
    geomsPayloadOk geoms = true ↔
      ∀ decl ∈ geoms, geomPayloadOk decl = true := by
  induction geoms with
  | nil =>
      constructor
      · intro _ decl hmem
        exact (List.not_mem_nil hmem).elim
      · intro _
        rfl
  | cons decl rest ih =>
      simp only [geomsPayloadOk, Bool.and_eq_true, ih, List.mem_cons,
        forall_eq_or_imp]

/-- The miss body ends the traversal without writing: it never holds the
    payload claim. -/
def missBodyOk (missBody : List RtGuardedOp) : Bool :=
  !(bodyWritesPayload missBody)

/-- The depth one closest-hit bounce needs, derived from its body: its
    recursive trace calls plus the bounce itself. -/
def geomDepthNeeds : RtGeomDecl → Nat
  | decl =>
      match decl.closest with
      | none => 0
      | some body => bodyTraceCalls body + 1

/-- The recursive trace depth of the declaration, derived from the bodies:
    the sum of every geometry's bounce needs. -/
def declDepthBound : List RtGeomDecl → Nat
  | [] => 0
  | decl :: rest => geomDepthNeeds decl + declDepthBound rest

/-- The checker's declaration decision: no NVIDIA family as an accelerator
    row, at least one geometry, matching hit bodies, the body-derived
    payload discipline, and a miss body that never writes. Depth, cost and
    payload authority are derived from the bodies and the held regions, never
    from declared numbers. -/
def declAdmissible (family : Nat) (geoms : List RtGeomDecl)
    (missBody : List RtGuardedOp) : Bool :=
  decide (family ≠ rtNvidiaFamily) && decide (geoms ≠ []) &&
    geomsOk geoms && geomsPayloadOk geoms && missBodyOk missBody

theorem declAdmissible_iff (family : Nat) (geoms : List RtGeomDecl)
    (missBody : List RtGuardedOp) :
    declAdmissible family geoms missBody = true ↔
      family ≠ rtNvidiaFamily ∧ geoms ≠ [] ∧ geomsOk geoms = true ∧
      geomsPayloadOk geoms = true ∧ missBodyOk missBody = true := by
  simp only [declAdmissible, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- One TLAS instance with resolved slots: the built BLAS, motion blur over
    its interval, and its visibility mask. -/
structure RtInstanceSlot where
  tlas : Nat
  blas : Nat
  motion : Bool
  mask : Nat
  deriving DecidableEq, Repr

/-- The raytracing frame over the existing accelerator dispatch machine.
    There is no second program point, queue, fence, completion answer or
    budget: `dispatch` is the `AccelDispatchState` of the accelerator, and
    traces move from submitted to completed by the same fence rule as
    `Accel/Dispatch`. Geometries carry kernel bodies the checker derives
    from; the BVH and payload regions are the held authority for the
    structures a trace reads and writes. `depth`, `cost`, `writer` and
    `stopped` are the run counters of the traversal, not declared numbers. -/
structure RtState where
  dispatch : AccelDispatchState := {}
  family : Nat := 2
  geoms : List RtGeomDecl := []
  missBody : List RtGuardedOp := []
  bvhRegions : List AccelRegion := []
  payloadRegions : List AccelRegion := []
  built : List Nat := []
  blasKind : List (Nat × RtGeomKind) := []
  blasSource : List (Nat × Nat) := []
  instances : List RtInstanceSlot := []
  depth : Nat := 0
  cost : Nat := 0
  writer : Option Nat := none
  stopped : Bool := false

/-- A BLAS builds from any geometry source exactly once. -/
def buildBlasAdmissible (state : RtState) (target : Nat) : Bool :=
  decide (target ∉ state.built)

theorem buildBlasAdmissible_iff (state : RtState) (target : Nat) :
    buildBlasAdmissible state target = true ↔ target ∉ state.built := by
  simp only [buildBlasAdmissible, decide_eq_true_eq]

def allInstancesBuilt : RtState → List (Nat × Bool × Nat) → Bool
  | _, [] => true
  | state, (blas, _, _) :: rest =>
      decide (blas ∈ state.built) && allInstancesBuilt state rest

theorem allInstancesBuilt_iff (state : RtState) (insts : List (Nat × Bool × Nat)) :
    allInstancesBuilt state insts = true ↔
      ∀ entry ∈ insts, entry.1 ∈ state.built := by
  induction insts with
  | nil =>
      constructor
      · intro _ entry hmem
        exact (List.not_mem_nil hmem).elim
      · intro _
        rfl
  | cons entry rest ih =>
      rcases entry with ⟨blas, motion, mask⟩
      simp only [allInstancesBuilt, Bool.and_eq_true, decide_eq_true_eq, ih,
        List.mem_cons, forall_eq_or_imp]

/-- A TLAS builds from built structures only, exactly once. -/
def buildTlasAdmissible (state : RtState) (tlas : Nat)
    (insts : List (Nat × Bool × Nat)) : Bool :=
  decide (tlas ∉ state.built) && allInstancesBuilt state insts

theorem buildTlasAdmissible_iff (state : RtState) (tlas : Nat)
    (insts : List (Nat × Bool × Nat)) :
    buildTlasAdmissible state tlas insts = true ↔
      tlas ∉ state.built ∧ ∀ entry ∈ insts, entry.1 ∈ state.built := by
  simp only [buildTlasAdmissible, Bool.and_eq_true, decide_eq_true_eq,
    allInstancesBuilt_iff state insts]

/-- The recorded build source of one structure: its topology at build time. -/
def blasSourceOf (state : RtState) (target : Nat) : Option Nat :=
  match state.blasSource.find? (fun entry => entry.1 == target) with
  | some (_, source) => some source
  | none => none

/-- A refit updates a built structure from new vertices of the same
    topology: the recorded build source must match the refit source. -/
def refitAdmissible (state : RtState) (target source : Nat) : Bool :=
  match blasSourceOf state target with
  | some recorded => decide (target ∈ state.built ∧ recorded = source)
  | none => false

theorem refitAdmissible_iff (state : RtState) (target source : Nat) :
    refitAdmissible state target source = true ↔
      target ∈ state.built ∧ blasSourceOf state target = some source := by
  simp only [refitAdmissible]
  cases hfind : blasSourceOf state target with
  | none =>
      simp only [hfind, reduceCtorEq, false_iff]
      intro h
      cases h.2
  | some recorded =>
      simp only [hfind, decide_eq_true_eq, Option.some.injEq]

/-- The held region authority covers a trace: both the BVH structures the
    traversal reads and the payload it writes are held. -/
def regionsHeld (state : RtState) : Bool :=
  decide (state.bvhRegions ≠ [] ∧ state.payloadRegions ≠ [])

/-- A trace runs on a built TLAS of an admitted family with held regions
    while the traversal is not stopped. -/
def traceAdmissible (state : RtState) (tlas : Nat) : Bool :=
  decide (tlas ∈ state.built ∧ state.stopped = false ∧
    state.family ≠ rtNvidiaFamily) && regionsHeld state

theorem traceAdmissible_iff (state : RtState) (tlas : Nat) :
    traceAdmissible state tlas = true ↔
      tlas ∈ state.built ∧ state.stopped = false ∧
      state.family ≠ rtNvidiaFamily ∧ regionsHeld state = true := by
  simp only [traceAdmissible, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- The payload slots one trace writes: the held payload region slots. -/
def traceWrittenRegions (state : RtState) : List Nat :=
  List.range state.payloadRegions.length

/-- The BVH slots one trace reads: the held BVH region slots. -/
def traceReadRegions (state : RtState) : List Nat :=
  List.range state.bvhRegions.length

/-- Advance the shared program point of the dispatch machine. -/
def advanceDispatch (state : RtState) : RtState :=
  { state with dispatch := { state.dispatch with pc := state.dispatch.pc + 1 } }

end Gabbro.Core.Ast.LowLevel.Raytracing
