module

public import Core.Ast.LowLevel.Accel.Raytrace.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Raytracing

open Gabbro.Core.Text

/-- Family identities selected by a raytracing declaration. AMD Ray
    Accelerators and the Intel RTU have catalogue rows; `rtVectorFamily`
    runs the same cells as ordinary vector code; `rtNvidiaFamily` (NVIDIA
    RT-Cores) is refused as an accelerator selection and needs the vendor
    component as an environment row. -/
def rtAmdFamily : Nat := 0
def rtIntelFamily : Nat := 1
def rtVectorFamily : Nat := 2
def rtNvidiaFamily : Nat := 3

/-- One geometry row with resolved program slots. `closest` may write the
    payload, `anyHit` only reads it, `intersect` produces the hit with its
    attributes. -/
structure RtGeomSlot where
  kind : RtGeomKind
  closest : Option Nat
  anyHit : Option Nat
  intersect : Option Nat
  deriving DecidableEq, Repr

/-- A hit program matches its geometry: triangles and curves use the closed
    tests and take no intersection program; spheres and custom primitives
    require one. A closest-hit program is always required. -/
def hitKindOk (slot : RtGeomSlot) : Bool :=
  match slot.kind with
  | .triangle => slot.intersect.isNone && slot.closest.isSome
  | .sphere => slot.intersect.isSome && slot.closest.isSome
  | .curve => slot.intersect.isNone && slot.closest.isSome
  | .custom => slot.intersect.isSome && slot.closest.isSome

theorem hitKindOk_triangle (closest anyHit intersect : Option Nat) :
    hitKindOk ⟨.triangle, closest, anyHit, intersect⟩ = true ↔
      intersect = none ∧ closest.isSome = true := by
  cases closest <;> cases intersect <;>
    simp only [hitKindOk, Option.isNone_some, Option.isNone_none,
      Option.isSome_some, Option.isSome_none, Bool.and_eq_true,
      Bool.true_and, Bool.false_and, reduceCtorEq, false_and, true_and,
      eq_self_iff_true]

theorem hitKindOk_sphere (closest anyHit intersect : Option Nat) :
    hitKindOk ⟨.sphere, closest, anyHit, intersect⟩ = true ↔
      intersect.isSome = true ∧ closest.isSome = true := by
  cases closest <;> cases intersect <;>
    simp only [hitKindOk, Option.isNone_some, Option.isNone_none,
      Option.isSome_some, Option.isSome_none, Bool.and_eq_true,
      Bool.true_and, Bool.false_and, reduceCtorEq, false_and, true_and,
      eq_self_iff_true]

theorem hitKindOk_curve (closest anyHit intersect : Option Nat) :
    hitKindOk ⟨.curve, closest, anyHit, intersect⟩ = true ↔
      intersect = none ∧ closest.isSome = true := by
  cases closest <;> cases intersect <;>
    simp only [hitKindOk, Option.isNone_some, Option.isNone_none,
      Option.isSome_some, Option.isSome_none, Bool.and_eq_true,
      Bool.true_and, Bool.false_and, reduceCtorEq, false_and, true_and,
      eq_self_iff_true]

theorem hitKindOk_custom (closest anyHit intersect : Option Nat) :
    hitKindOk ⟨.custom, closest, anyHit, intersect⟩ = true ↔
      intersect.isSome = true ∧ closest.isSome = true := by
  cases closest <;> cases intersect <;>
    simp only [hitKindOk, Option.isNone_some, Option.isNone_none,
      Option.isSome_some, Option.isSome_none, Bool.and_eq_true,
      Bool.true_and, Bool.false_and, reduceCtorEq, false_and, true_and,
      eq_self_iff_true]

def geomsOk : List RtGeomSlot → Bool
  | [] => true
  | slot :: rest => hitKindOk slot && geomsOk rest

theorem geomsOk_iff (geoms : List RtGeomSlot) :
    geomsOk geoms = true ↔ ∀ slot ∈ geoms, hitKindOk slot = true := by
  induction geoms with
  | nil =>
      constructor
      · intro _ slot hmem
        exact (List.not_mem_nil hmem).elim
      · intro _
        rfl
  | cons slot rest ih =>
      simp only [geomsOk, Bool.and_eq_true, ih, List.mem_cons,
        forall_eq_or_imp]

/-- The checker's declaration decision: no NVIDIA family as an accelerator
    row, at least one geometry, a positive depth bound, distinct payload and
    attribute slots, and matching hit programs. -/
def declAdmissible (family : Nat) (geoms : List RtGeomSlot)
    (payload attrs maxDepth : Nat) : Bool :=
  decide (family ≠ rtNvidiaFamily) && decide (geoms ≠ []) &&
    decide (0 < maxDepth) && decide (payload ≠ attrs) && geomsOk geoms

theorem declAdmissible_iff (family : Nat) (geoms : List RtGeomSlot)
    (payload attrs maxDepth : Nat) :
    declAdmissible family geoms payload attrs maxDepth = true ↔
      family ≠ rtNvidiaFamily ∧ geoms ≠ [] ∧ 0 < maxDepth ∧ payload ≠ attrs ∧
      geomsOk geoms = true := by
  simp only [declAdmissible, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- One TLAS instance with resolved slots: the built BLAS, motion blur over
    its interval, and its visibility mask. -/
structure RtInstanceSlot where
  tlas : Nat
  blas : Nat
  motion : Bool
  mask : Nat
  deriving DecidableEq, Repr

/-- The raytracing part of the machine frame. `built` holds every built
    structure, `blasKind` its geometry kind, `instances` the TLAS wirings with
    motion and masks, and `writer` the linear payload claim of a closest-hit. -/
structure RtState where
  family : Nat := 2
  geoms : List RtGeomSlot := []
  miss : Nat := 0
  payload : Nat := 0
  attrs : Nat := 0
  maxDepth : Nat := 0
  budget : Nat := 0
  built : List Nat := []
  blasKind : List (Nat × RtGeomKind) := []
  instances : List RtInstanceSlot := []
  compacted : List Nat := []
  opacity : List Nat := []
  displacement : List Nat := []
  refitAllowed : List Nat := []
  depth : Nat := 0
  cost : Nat := 0
  writer : Option Nat := none
  stopped : Bool := false
  deriving DecidableEq, Repr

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

/-- A refit updates a built structure from new vertices. -/
def refitAdmissible (state : RtState) (target : Nat) : Bool :=
  decide (target ∈ state.built)

theorem refitAdmissible_iff (state : RtState) (target : Nat) :
    refitAdmissible state target = true ↔ target ∈ state.built := by
  simp only [refitAdmissible, decide_eq_true_eq]

/-- A trace runs on a built TLAS of an admitted family while the traversal
    is not stopped. -/
def traceAdmissible (state : RtState) (tlas : Nat) : Bool :=
  decide (tlas ∈ state.built ∧ state.stopped = false ∧ state.family ≠ rtNvidiaFamily)

theorem traceAdmissible_iff (state : RtState) (tlas : Nat) :
    traceAdmissible state tlas = true ↔
      tlas ∈ state.built ∧ state.stopped = false ∧ state.family ≠ rtNvidiaFamily := by
  simp only [traceAdmissible, decide_eq_true_eq]

/-- One bounce stays within the depth and cost bounds: a closest-hit bounce
    takes one depth and one cost, an any-hit only one cost. -/
def bounceBudgetOk (state : RtState) (isClosest : Bool) : Bool :=
  (if isClosest then decide (state.depth + 1 ≤ state.maxDepth) else true) &&
    decide (state.cost + 1 ≤ state.budget)

theorem bounceBudgetOk_iff (state : RtState) (isClosest : Bool) :
    bounceBudgetOk state isClosest = true ↔
      (isClosest = true → state.depth + 1 ≤ state.maxDepth) ∧
      state.cost + 1 ≤ state.budget := by
  cases isClosest with
  | true =>
      simp only [bounceBudgetOk, if_true, Bool.and_eq_true,
        decide_eq_true_eq]
      constructor
      · intro h
        exact ⟨fun _ => h.1, h.2⟩
      · intro h
        exact ⟨h.1 True.intro, h.2⟩
  | false =>
      simp only [bounceBudgetOk, if_false, Bool.true_and,
        decide_eq_true_eq, reduceCtorEq, false_implies, true_and]

/-- Payload linearity: only a closest-hit writes, and only while no writer
    holds the payload. An any-hit write is refused. -/
def claimPayloadAdmissible (state : RtState) (isClosest : Bool) : Bool :=
  match isClosest with
  | true => state.writer.isNone
  | false => false

theorem claimPayload_iff (state : RtState) (isClosest : Bool) :
    claimPayloadAdmissible state isClosest = true ↔
      isClosest = true ∧ state.writer = none := by
  cases isClosest with
  | true =>
      constructor
      · intro h
        cases hw : state.writer with
        | none => exact ⟨rfl, rfl⟩
        | some w =>
            simp only [claimPayloadAdmissible, hw, Option.isNone_some] at h
            cases h
      · intro h
        cases h with
        | intro _ hw =>
            simp only [claimPayloadAdmissible, hw, Option.isNone_none]
  | false =>
      simp only [claimPayloadAdmissible, reduceCtorEq, false_and]

/-- The hit result of one program: ignore the hit, accept it, or terminate
    the traversal. -/
inductive RtHitResult where
  | ignore
  | accept
  | terminate
  deriving DecidableEq, Repr

/-- Observable outcomes. A missing slot, handle or layout byte takes the
    else channel; no operation halts. -/
inductive RtOutcome where
  | declared
  | built (id : Nat)
  | refitted (id : Nat)
  | hitAccepted (mask : Nat)
  | hitIgnored
  | hitTerminated
  | missed
  | payloadWritten
  | reordered
  | elseChannel (handler : Nat)
  deriving DecidableEq, Repr

def RtOutcome.halts : RtOutcome → Bool
  | _ => false

def RtOutcome.channel : RtOutcome → Option Nat
  | .elseChannel handler => some handler
  | _ => none

/-- Execute one hit program: a refused payload claim or an exhausted bound
    takes the else channel with an unchanged frame. A closest-hit claims the
    linear payload and takes one depth; `terminate` stops the traversal. -/
def executeHit (state : RtState) (prog : Nat) (isClosest : Bool)
    (result : RtHitResult) (handler : Nat) : Option (RtState × RtOutcome) :=
  if claimPayloadAdmissible state isClosest = false then
    some (state, .elseChannel handler)
  else if bounceBudgetOk state isClosest = false then
    some (state, .elseChannel handler)
  else match result with
    | .ignore => some ({ state with cost := state.cost + 1, depth := state.depth + (if isClosest then 1 else 0), writer := if isClosest then some prog else state.writer }, .hitIgnored)
    | .accept => some ({ state with cost := state.cost + 1, depth := state.depth + (if isClosest then 1 else 0), writer := if isClosest then some prog else state.writer }, .hitAccepted state.family)
    | .terminate => some ({ state with cost := state.cost + 1, depth := state.depth + (if isClosest then 1 else 0), writer := if isClosest then some prog else state.writer, stopped := true }, .hitTerminated)

/-- Release the linear payload at the end of a trace. -/
def releasePayload (state : RtState) : RtState :=
  { state with writer := none }

/-- A trace runs one hit program of its TLAS. -/
def evaluateTrace (state : RtState) (tlas prog : Nat) (isClosest : Bool)
    (result : RtHitResult) (mask handler : Nat) : Option (RtState × RtOutcome) :=
  if traceAdmissible state tlas = false then
    some (state, .elseChannel handler)
  else
    executeHit state prog isClosest result handler

/-- Build one BLAS and record its kind, compaction and micro-map flags. -/
def evaluateBuildBlas (state : RtState) (target : Nat) (kind : RtGeomKind)
    (compact allowRefit hasOpacity hasDisplacement : Bool)
    (handler : Nat) : Option (RtState × RtOutcome) :=
  if buildBlasAdmissible state target = false then
    some (state, .elseChannel handler)
  else
    some ({ state with built := target :: state.built, blasKind := (target, kind) :: state.blasKind, compacted := if compact then target :: state.compacted else state.compacted, refitAllowed := if allowRefit then target :: state.refitAllowed else state.refitAllowed, opacity := if hasOpacity then target :: state.opacity else state.opacity, displacement := if hasDisplacement then target :: state.displacement else state.displacement }, .built target)

/-- Build one TLAS from built structures only, wiring instances with their
    motion flags and masks. -/
def evaluateBuildTlas (state : RtState) (tlas : Nat)
    (insts : List (Nat × Bool × Nat))
    (handler : Nat) : Option (RtState × RtOutcome) :=
  if buildTlasAdmissible state tlas insts = false then
    some (state, .elseChannel handler)
  else
    some ({ state with built := tlas :: state.built, instances := insts.map (fun entry => ⟨tlas, entry.1, entry.2.1, entry.2.2⟩) ++ state.instances }, .built tlas)

/-- Refit a built structure from new vertices. -/
def evaluateRefit (state : RtState) (target source : Nat)
    (handler : Nat) : Option (RtState × RtOutcome) :=
  if refitAdmissible state target = false then
    some (state, .elseChannel handler)
  else
    some (state, .refitted target)

/-- Reorder hit lanes by key. The result is a permutation of the hits.
    Insertion sort keeps the function structurally recursive, so the kernel
    evaluates it on closed lanes. -/
def rtInsert (key : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [key]
  | head :: tail =>
      if key.1 ≤ head.1 then key :: head :: tail else head :: rtInsert key tail

def rtSort : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | head :: tail => rtInsert head (rtSort tail)

def rtReorderHits (keys hits : List Nat) : List Nat :=
  (rtSort (keys.zip hits)).map Prod.snd

def reorderAdmissible (keys hits : List Nat) : Bool :=
  decide (keys.length = hits.length)

theorem reorderAdmissible_iff (keys hits : List Nat) :
    reorderAdmissible keys hits = true ↔ keys.length = hits.length := by
  simp only [reorderAdmissible, decide_eq_true_eq]

def evaluateReorder (keys hits : List Nat)
    (handler : Nat) : Option (List Nat × RtOutcome) :=
  if reorderAdmissible keys hits = false then
    some (hits, .elseChannel handler)
  else
    some (rtReorderHits keys hits, .reordered)

/-- Erase the payload of ended lanes at the end of a group: kept by every
    compute kernel, so no secret is left behind. -/
def rtErasePayload (ended : List Nat) (payload : List (Nat × Nat)) : List (Nat × Nat) :=
  payload.filter (fun entry => decide (entry.1 ∉ ended))

/-- The payload slot of a lane: one slot per lane, so lanes never share. -/
def rtLaneSlot (base lane : Nat) : Nat := base + lane

/-- The typed shader-binding table the compiler generates from the
    declaration: one entry per bound program, never written by hand. -/
structure RtSbtEntry where
  geom : Nat
  kind : RtGeomKind
  prog : Nat
  role : Nat
  deriving DecidableEq, Repr

/-- An entry matches its geometry: an intersection entry (role 2) never
    belongs to a triangle. Closest (0) and any-hit (1) entries always match;
    their presence is decided at the declaration. -/
def sbtEntryOk (kind : RtGeomKind) (role : Nat) : Bool :=
  if role == 2 then kind != .triangle else true

def sbtRoleEntries (geom : Nat) (kind : RtGeomKind) (role : Nat) :
    Option Nat → List RtSbtEntry
  | some prog => [⟨geom, kind, prog, role⟩]
  | none => []

def sbtFromDeclAux : Nat → List RtGeomSlot → List RtSbtEntry
  | _, [] => []
  | idx, slot :: rest =>
      sbtRoleEntries idx slot.kind 0 slot.closest ++
      sbtRoleEntries idx slot.kind 1 slot.anyHit ++
      sbtRoleEntries idx slot.kind 2 slot.intersect ++
      sbtFromDeclAux (idx + 1) rest

def sbtFromDecl (geoms : List RtGeomSlot) : List RtSbtEntry :=
  sbtFromDeclAux 0 geoms

end Gabbro.Core.Ast.LowLevel.Raytracing
