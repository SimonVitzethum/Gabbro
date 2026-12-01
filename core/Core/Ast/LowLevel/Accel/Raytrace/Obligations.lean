module

public import Core.Ast.LowLevel.Accel.Raytrace.Elaborate
public import Core.Katalog.Rows.Raytrace

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Raytracing

open Gabbro.Core.Text Katalog

/-- Every declaration prints to exactly its canonical token production. -/
def RtDeclPrintAussage : Prop :=
  ∀ (form : RtDeclForm) (tree : RtDeclTree form),
    tree.production (tree.printPieces.map PrintedToken.value)

/-- Every operation prints to exactly its canonical token production. -/
def RtOpPrintAussage : Prop :=
  ∀ (form : RtOpForm) (tree : RtOpTree form),
    tree.production (tree.printPieces.map PrintedToken.value)

/-- Scope resolution never invents a family, program, slot or handler, for
    declarations and for operations. -/
def RtElaborateAussage : Prop :=
  (∀ (form : RtDeclForm) (tree : RtDeclTree form) (scope : RtScope)
      (slots : RtDeclSlots),
      elaborateRtDecl scope tree = some slots →
        RtElaborationResult tree scope slots) ∧
  (∀ (form : RtOpForm) (tree : RtOpTree form) (scope : RtScope)
      (op : RtOpInstruction),
      elaborateRtOp scope tree = some op →
        RtOpElaborationResult tree scope op)

/-- The declaration decision is sound and complete for its written
    conditions: family, geometries, depth bound, distinct payload and
    attributes, and matching hit programs. -/
def RtDeclCheckAussage : Prop :=
  (∀ family geoms payload attrs maxDepth,
      declAdmissible family geoms payload attrs maxDepth = true →
        family ≠ rtNvidiaFamily ∧ geoms ≠ [] ∧ 0 < maxDepth ∧ payload ≠ attrs ∧
        geomsOk geoms = true) ∧
  (∀ family geoms payload attrs maxDepth,
      family ≠ rtNvidiaFamily → geoms ≠ [] → 0 < maxDepth → payload ≠ attrs →
        geomsOk geoms = true →
        declAdmissible family geoms payload attrs maxDepth = true)

/-- Recursion depth: a closest-hit bounce is admitted only below the maximum
    depth, and a bounce at the bound takes the else channel. -/
def RtDepthBoundAussage : Prop :=
  (∀ state prog result handler next outcome,
      claimPayloadAdmissible state true = true →
      bounceBudgetOk state true = true →
      executeHit state prog true result handler = some (next, outcome) →
        outcome.channel = none ∧ next.depth = state.depth + 1) ∧
  (∀ state prog result handler,
      state.depth + 1 > state.maxDepth →
      executeHit state prog true result handler =
        some (state, .elseChannel handler))

/-- The depth bound is really decided: a bounce at the bound is refused. -/
def RtDepthRefusedErfuellbarAussage : Prop :=
  ∃ state prog result handler,
    state.depth + 1 > state.maxDepth ∧
    executeHit state prog true result handler =
      some (state, .elseChannel handler)

/-- Cost bound: every hit takes one cost, and an exhausted budget takes the
    else channel with an unchanged frame. -/
def RtCostBoundAussage : Prop :=
  (∀ state prog isClosest result handler next outcome,
      executeHit state prog isClosest result handler = some (next, outcome) →
      outcome.channel = none → next.cost = state.cost + 1) ∧
  (∀ state prog isClosest result handler,
      state.cost + 1 > state.budget →
      executeHit state prog isClosest result handler =
        some (state, .elseChannel handler))

/-- The cost bound is really decided: a hit over budget is refused. -/
def RtCostRefusedErfuellbarAussage : Prop :=
  ∃ state prog isClosest result handler,
    state.cost + 1 > state.budget ∧
    executeHit state prog isClosest result handler =
      some (state, .elseChannel handler)

/-- Payload linearity: only a closest-hit writes, and only while no writer
    holds the payload; an any-hit write is refused; after a closest-hit
    bounce the payload is claimed until its release. -/
def RtPayloadLinearAussage : Prop :=
  (∀ state prog handler next outcome,
      executeHit state prog false .accept handler = some (next, outcome) →
      outcome.channel = none → next.writer = state.writer) ∧
  (∀ state prog handler,
      executeHit state prog false .accept handler =
        some (state, .elseChannel handler)) ∧
  (∀ state prog handler next outcome,
      claimPayloadAdmissible state true = true →
      bounceBudgetOk state true = true →
      executeHit state prog true .accept handler = some (next, outcome) →
        next.writer = some prog ∧ outcome = .hitAccepted state.family) ∧
  (∀ state prog prog2 handler next outcome,
      executeHit state prog true .accept handler = some (next, outcome) →
      outcome.channel = none →
      claimPayloadAdmissible next true = false ∧
      executeHit next prog2 true .accept handler =
        some (next, .elseChannel handler)) ∧
  (∀ state prog handler next outcome,
      executeHit state prog true .accept handler = some (next, outcome) →
      outcome.channel = none →
      claimPayloadAdmissible (releasePayload next) true = true)

/-- An any-hit write is refused on a real program state. -/
def RtPayloadRefusedErfuellbarAussage : Prop :=
  ∃ state prog handler,
    executeHit state prog false .accept handler =
      some (state, .elseChannel handler)

/-- Hit programs match their geometry: triangles and curves take no
    intersection program, spheres and custom primitives require one, and a
    closest-hit is always required. -/
def RtHitKindAussage : Prop :=
  (∀ closest anyHit intersect,
      hitKindOk ⟨.triangle, closest, anyHit, intersect⟩ = true ↔
        intersect = none ∧ closest.isSome = true) ∧
  (∀ closest anyHit intersect,
      hitKindOk ⟨.sphere, closest, anyHit, intersect⟩ = true ↔
        intersect.isSome = true ∧ closest.isSome = true) ∧
  (∀ closest anyHit intersect,
      hitKindOk ⟨.curve, closest, anyHit, intersect⟩ = true ↔
        intersect = none ∧ closest.isSome = true) ∧
  (∀ closest anyHit intersect,
      hitKindOk ⟨.custom, closest, anyHit, intersect⟩ = true ↔
        intersect.isSome = true ∧ closest.isSome = true)

/-- The kind rule is really decided: a triangle with an intersection program
    and a sphere without one are both refused. -/
def RtHitKindRefusedErfuellbarAussage : Prop :=
  (∃ closest anyHit intersect,
      intersect ≠ none ∧
      hitKindOk ⟨.triangle, closest, anyHit, intersect⟩ = false) ∧
  (∃ closest anyHit,
      hitKindOk ⟨.sphere, closest, anyHit, none⟩ = false)

/-- Instances come from built structures only: a TLAS with an unbuilt BLAS
    takes the else channel with an unchanged frame. -/
def RtInstanceBuiltAussage : Prop :=
  (∀ state tlas insts handler next outcome,
      evaluateBuildTlas state tlas insts handler = some (next, outcome) →
      outcome.channel = none →
        ∀ entry ∈ insts, entry.1 ∈ state.built) ∧
  (∀ state tlas insts handler entry,
      entry ∈ insts → entry.1 ∉ state.built →
      evaluateBuildTlas state tlas insts handler =
        some (state, .elseChannel handler))

/-- The instance rule is really decided: a TLAS over an unbuilt BLAS. -/
def RtInstanceRefusedErfuellbarAussage : Prop :=
  ∃ state tlas insts handler,
    (∃ entry ∈ insts, entry.1 ∉ state.built) ∧
    evaluateBuildTlas state tlas insts handler =
      some (state, .elseChannel handler)

/-- A refit updates a built structure; refitting an unbuilt one takes the
    else channel. -/
def RtRefitAussage : Prop :=
  (∀ state target source handler next outcome,
      evaluateRefit state target source handler = some (next, outcome) →
      outcome.channel = none → target ∈ state.built ∧ next = state) ∧
  (∀ state target source handler,
      target ∉ state.built →
      evaluateRefit state target source handler =
        some (state, .elseChannel handler))

/-- The refit rule is really decided: refit of an unbuilt structure. -/
def RtRefitRefusedErfuellbarAussage : Prop :=
  ∃ state target source handler,
    target ∉ state.built ∧
    evaluateRefit state target source handler =
      some (state, .elseChannel handler)

/-- Hardware families: AMD and Intel rows are well formed and grant the ray
    units; NVIDIA is refused as an accelerator selection; without a unit the
    same trace is admitted as with one. -/
def RtHardwareAussage : Prop :=
  AcceleratorRow.amdRay.gut ∧ AcceleratorRow.intelRtu.gut ∧
  RaytraceRowsGrantRayAussage ∧
  (∀ geoms payload attrs maxDepth,
      declAdmissible rtNvidiaFamily geoms payload attrs maxDepth = false) ∧
  (∀ (state : RtState) (tlas : Nat),
      (traceAdmissible { state with family := rtAmdFamily } tlas = true ↔
        tlas ∈ state.built ∧ state.stopped = false) ∧
      (traceAdmissible { state with family := rtVectorFamily } tlas = true ↔
        tlas ∈ state.built ∧ state.stopped = false))

/-- The NVIDIA refusal is really decided on a real declaration shape. -/
def RtFamilyRefusedErfuellbarAussage : Prop :=
  ∃ geoms payload attrs maxDepth,
    declAdmissible rtNvidiaFamily geoms payload attrs maxDepth = false

/-- Reordering is a permutation by key; mismatched lanes take the else
    channel with unchanged hits. -/
def RtReorderPermAussage : Prop :=
  (∀ keys hits,
      reorderAdmissible keys hits = true →
      (rtReorderHits keys hits).Perm hits) ∧
  (∀ keys hits handler,
      keys.length ≠ hits.length →
      evaluateReorder keys hits handler = some (hits, .elseChannel handler))

/-- The reorder rule is really decided: mismatched lanes are refused. -/
def RtReorderRefusedErfuellbarAussage : Prop :=
  ∃ keys hits handler,
    keys.length ≠ hits.length ∧
    evaluateReorder keys hits handler = some (hits, .elseChannel handler)

/-- The typed shader-binding table the compiler generates from the
    declaration: every entry matches its geometry. It is never written by
    hand; there is no surface form for it. -/
def RtSbtTypedAussage : Prop :=
  ∀ geoms,
    geomsOk geoms = true →
    ∀ entry ∈ sbtFromDecl geoms, sbtEntryOk entry.kind entry.role = true

/-- Memory, isolation and erasure like compute kernels: lanes own disjoint
    payload slots, and the group-end erasure drops exactly the ended lanes. -/
def RtMemoryIsolationAussage : Prop :=
  (∀ base lane1 lane2,
      lane1 ≠ lane2 → rtLaneSlot base lane1 ≠ rtLaneSlot base lane2) ∧
  (∀ ended payload slot,
      slot ∈ ended → (rtErasePayload ended payload).find? (fun e => e.1 == slot) = none) ∧
  (∀ ended payload entry,
      entry ∈ payload → entry.1 ∉ ended →
      entry ∈ rtErasePayload ended payload)

/-- A pathtracer kernel with a bounce, an any-hit alphatest, instances with
    motion, and a build/refit sequence is admitted end to end: declaration,
    both BLAS builds, the TLAS build, the refit, two closest bounces within
    depth and budget, and a reorder of the hit lanes. -/
def RaytracePathtracerErfuellbarAussage : Prop :=
  ∃ (declState : RtState) (s1 s2 s3 s4 s5 s6 : RtState) (keys : List Nat),
    declAdmissible rtAmdFamily
      [⟨.triangle, some 0, some 1, none⟩, ⟨.sphere, some 2, none, some 3⟩]
      4 5 2 = true ∧
    evaluateBuildBlas declState 10 .triangle true false false false 99 =
      some (s1, .built 10) ∧
    evaluateBuildBlas s1 11 .sphere true false false false 99 =
      some (s2, .built 11) ∧
    evaluateBuildTlas s2 12 [(10, true, 1), (11, false, 1)] 99 =
      some (s3, .built 12) ∧
    evaluateRefit s3 10 20 99 = some (s4, .refitted 10) ∧
    evaluateTrace s4 12 0 true .accept 1 99 = some (s5, .hitAccepted rtAmdFamily) ∧
    evaluateTrace (releasePayload s5) 12 0 true .accept 1 99 =
      some (s6, .hitAccepted rtAmdFamily) ∧
    evaluateReorder keys [7, 8] 99 = some (rtReorderHits keys [7, 8], .reordered)

/-- A miss ends the traversal without writing, and `terminate` stops it:
    both with an unchanged payload claim. -/
def RtMissTerminateAussage : Prop :=
  (∀ state prog handler next outcome,
      claimPayloadAdmissible state true = true →
      bounceBudgetOk state true = true →
      state.stopped = false →
      executeHit state prog true .ignore handler = some (next, outcome) →
        outcome = .hitIgnored ∧ next.stopped = false) ∧
  (∀ state prog handler next outcome,
      bounceBudgetOk state true = true →
      claimPayloadAdmissible state true = true →
      executeHit state prog true .terminate handler = some (next, outcome) →
        outcome = .hitTerminated ∧ next.stopped = true)

/-- No operation halts: every outcome carries at most its else channel. -/
def RtNoHaltAussage : Prop :=
  ∀ outcome : RtOutcome, outcome.halts = false

/-- The complete proved statement of the declaration and operation forms. -/
def RtFormAussage : Prop :=
  RtDeclPrintAussage ∧ RtOpPrintAussage ∧ RtElaborateAussage ∧
    RaytracePathtracerErfuellbarAussage

/-- The complete proved packet of the raytracing family. -/
def RtAussage : Prop :=
  RtFormAussage ∧ RtDeclCheckAussage ∧ RtDepthBoundAussage ∧
    RtDepthRefusedErfuellbarAussage ∧ RtCostBoundAussage ∧
    RtCostRefusedErfuellbarAussage ∧ RtPayloadLinearAussage ∧
    RtPayloadRefusedErfuellbarAussage ∧ RtHitKindAussage ∧
    RtHitKindRefusedErfuellbarAussage ∧ RtInstanceBuiltAussage ∧
    RtInstanceRefusedErfuellbarAussage ∧ RtRefitAussage ∧
    RtRefitRefusedErfuellbarAussage ∧ RtHardwareAussage ∧
    RtFamilyRefusedErfuellbarAussage ∧ RtReorderPermAussage ∧
    RtReorderRefusedErfuellbarAussage ∧ RtSbtTypedAussage ∧
    RtMemoryIsolationAussage ∧ RtMissTerminateAussage ∧ RtNoHaltAussage

end Gabbro.Core.Ast.LowLevel.Raytracing
