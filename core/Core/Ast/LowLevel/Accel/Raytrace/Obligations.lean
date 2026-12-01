module

public import Core.Ast.LowLevel.Accel.Raytrace.Elaborate
public import Core.Katalog.Rows.Raytrace

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Raytracing

open Gabbro.Core.Text Katalog
open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.AccelDispatch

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
    conditions: family, geometries, the body-derived payload discipline and
    a miss body that never writes. -/
def RtDeclCheckAussage : Prop :=
  (∀ family geoms missBody,
      declAdmissible family geoms missBody = true →
        family ≠ rtNvidiaFamily ∧ geoms ≠ [] ∧ geomsOk geoms = true ∧
        geomsPayloadOk geoms = true ∧ missBodyOk missBody = true) ∧
  (∀ family geoms missBody,
      family ≠ rtNvidiaFamily → geoms ≠ [] →
        geomsOk geoms = true → geomsPayloadOk geoms = true →
        missBodyOk missBody = true →
        declAdmissible family geoms missBody = true)

/-- Recursion depth: a closest-hit bounce is admitted only below the
    body-derived bound, and a bounce past the bound takes the else channel. -/
def RtDepthBoundAussage : Prop :=
  (∀ state geom body result handler next outcome,
      claimPayloadAdmissible state body true = true →
      bounceBudgetOk state body true = true →
      executeHit state geom body true result handler = some (next, outcome) →
        outcome.channel = none →
        next.depth = state.depth + (bodyTraceCalls body + 1)) ∧
  (∀ state geom body result handler,
      state.depth + (bodyTraceCalls body + 1) >
        declDepthBound state.geoms →
      executeHit state geom body true result handler =
        some (state, .elseChannel handler))

/-- The depth bound is really decided: a bounce past the bound is refused. -/
def RtDepthRefusedErfuellbarAussage : Prop :=
  ∃ state geom body result handler,
    state.depth + (bodyTraceCalls body + 1) >
      declDepthBound state.geoms ∧
    executeHit state geom body true result handler =
      some (state, .elseChannel handler)

/-- Cost bound: every hit takes its body-derived cost plus one from the
    shared dispatch budget, and an exhausted budget takes the else channel
    with an unchanged frame. -/
def RtCostBoundAussage : Prop :=
  (∀ state geom body isClosest result handler next outcome,
      executeHit state geom body isClosest result handler =
        some (next, outcome) →
      outcome.channel = none →
        next.cost = state.cost + (bodyCost body + 1)) ∧
  (∀ state geom body isClosest result handler,
      state.cost + (bodyCost body + 1) > state.dispatch.budget →
      executeHit state geom body isClosest result handler =
        some (state, .elseChannel handler))

/-- The cost bound is really decided: a hit over budget is refused. -/
def RtCostRefusedErfuellbarAussage : Prop :=
  ∃ state geom body isClosest result handler,
    state.cost + (bodyCost body + 1) > state.dispatch.budget ∧
    executeHit state geom body isClosest result handler =
      some (state, .elseChannel handler)

/-- Payload linearity derived from the bodies: an any-hit run never claims,
    a writing any-hit body is refused, a writing closest-hit bounce claims
    until its release, and the release frees the claim for the next bounce. -/
def RtPayloadLinearAussage : Prop :=
  (∀ state geom body handler next outcome,
      executeHit state geom body false .accept handler = some (next, outcome) →
      outcome.channel = none → next.writer = state.writer) ∧
  (∀ state geom body handler,
      bodyWritesPayload body = true →
      executeHit state geom body false .accept handler =
        some (state, .elseChannel handler)) ∧
  (∀ state geom body handler next outcome,
      claimPayloadAdmissible state body true = true →
      bounceBudgetOk state body true = true →
      bodyWritesPayload body = true →
      executeHit state geom body true .accept handler = some (next, outcome) →
        next.writer = some geom ∧ outcome = .hitAccepted state.family) ∧
  (∀ state geom body geom2 body2 handler next outcome,
      bodyWritesPayload body = true →
      executeHit state geom body true .accept handler = some (next, outcome) →
      outcome.channel = none →
      claimPayloadAdmissible next body2 true = true →
      bounceBudgetOk next body2 true = true →
      bodyWritesPayload body2 = true →
      executeHit next geom2 body2 true .accept handler =
        some (next, .elseChannel handler)) ∧
  (∀ state geom body handler next outcome,
      bodyWritesPayload body = true →
      executeHit state geom body true .accept handler = some (next, outcome) →
      outcome.channel = none →
      claimPayloadAdmissible (releasePayload next) body true = true)

/-- A writing any-hit body is refused on a real program state. -/
def RtPayloadRefusedErfuellbarAussage : Prop :=
  ∃ state geom body handler,
    bodyWritesPayload body = true ∧
    executeHit state geom body false .accept handler =
      some (state, .elseChannel handler)

/-- Hit bodies match their geometry: triangles and curves take no
    intersection body, spheres and custom primitives require one, and a
    closest-hit body is always required. -/
def RtHitKindAussage : Prop :=
  (∀ closest anyHit intersect,
      hitKindOk ⟨.triangle, closest, anyHit, intersect⟩ = true ↔
        (intersect : Option (List RtGuardedOp)) = none ∧
          (closest : Option (List RtGuardedOp)).isSome = true) ∧
  (∀ closest anyHit intersect,
      hitKindOk ⟨.sphere, closest, anyHit, intersect⟩ = true ↔
        (intersect : Option (List RtGuardedOp)).isSome = true ∧
          (closest : Option (List RtGuardedOp)).isSome = true) ∧
  (∀ closest anyHit intersect,
      hitKindOk ⟨.curve, closest, anyHit, intersect⟩ = true ↔
        (intersect : Option (List RtGuardedOp)) = none ∧
          (closest : Option (List RtGuardedOp)).isSome = true) ∧
  (∀ closest anyHit intersect,
      hitKindOk ⟨.custom, closest, anyHit, intersect⟩ = true ↔
        (intersect : Option (List RtGuardedOp)).isSome = true ∧
          (closest : Option (List RtGuardedOp)).isSome = true)

/-- The kind rule is really decided: a triangle with an intersection body
    and a sphere without one are both refused. -/
def RtHitKindRefusedErfuellbarAussage : Prop :=
  (∃ closest anyHit intersect,
      (intersect : Option (List RtGuardedOp)) ≠ none ∧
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

/-- A refit updates a built structure of the same topology; refitting an
    unbuilt structure or one of another topology takes the else channel. -/
def RtRefitAussage : Prop :=
  (∀ state target source handler next outcome,
      evaluateRefit state target source handler = some (next, outcome) →
      outcome.channel = none →
        target ∈ state.built ∧
        blasSourceOf state target = some source ∧
        next = advanceDispatch state) ∧
  (∀ state target source handler,
      target ∉ state.built ∨ blasSourceOf state target ≠ some source →
      evaluateRefit state target source handler =
        some (state, .elseChannel handler))

/-- The refit rule is really decided: refit of an unbuilt structure and
    refit of another topology. -/
def RtRefitRefusedErfuellbarAussage : Prop :=
  (∃ state target source handler,
      target ∉ state.built ∧
      evaluateRefit state target source handler =
        some (state, .elseChannel handler)) ∧
  (∃ state target source handler,
      target ∈ state.built ∧ blasSourceOf state target ≠ some source ∧
      evaluateRefit state target source handler =
        some (state, .elseChannel handler))

/-- Hardware families: AMD and Intel rows are well formed and grant the ray
    units; NVIDIA is refused as an accelerator selection; without a unit the
    same trace is admitted as with one. -/
def RtHardwareAussage : Prop :=
  AcceleratorRow.amdRay.gut ∧ AcceleratorRow.intelRtu.gut ∧
  RaytraceRowsGrantRayAussage ∧
  (∀ geoms missBody,
      declAdmissible rtNvidiaFamily geoms missBody = false) ∧
  (∀ (state : RtState) (tlas : Nat),
      (traceAdmissible { state with family := rtAmdFamily } tlas = true ↔
        tlas ∈ state.built ∧ state.stopped = false ∧
        regionsHeld state = true) ∧
      (traceAdmissible { state with family := rtVectorFamily } tlas = true ↔
        tlas ∈ state.built ∧ state.stopped = false ∧
        regionsHeld state = true))

/-- The NVIDIA refusal is really decided on a real declaration shape. -/
def RtFamilyRefusedErfuellbarAussage : Prop :=
  ∃ geoms missBody,
    declAdmissible rtNvidiaFamily geoms missBody = false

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

/-- Memory and isolation over the held regions: an accepted trace writes
    only into the held payload regions and reads only the held BVH regions,
    and the group-end erasure step clears exactly the secret group and
    private regions. -/
def RtMemoryIsolationAussage : Prop :=
  (∀ state tlas geom isClosest result mask handler next outcome,
      evaluateTrace state tlas geom isClosest result mask handler =
        some (next, outcome) →
      outcome.channel = none →
        regionsHeld state = true ∧
        (∀ region ∈ traceWrittenRegions state,
          region < state.payloadRegions.length) ∧
        (∀ region ∈ traceReadRegions state,
          region < state.bvhRegions.length)) ∧
  (∀ (regions : List AccelRegion) (index : Nat) (region : AccelRegion),
      regions[index]? = some region → region.secret = true →
      (region.space = .group ∨ region.space = AccelMemClass.«private») →
      (eraseGroupEnd regions)[index]? =
        some { region with extent := ⟨region.extent.von, region.extent.von⟩,
          cleared := true }) ∧
  (∀ (regions : List AccelRegion) (index : Nat) (region : AccelRegion),
      regions[index]? = some region →
      (region.secret = false ∨
        (region.space ≠ .group ∧ region.space ≠ AccelMemClass.«private»)) →
      (eraseGroupEnd regions)[index]? = some region)

/-- A completed trace is one that was submitted on its TLAS and whose fence
    the device has reached on the shared dispatch queue; it moves into the
    completed ledger of the dispatch machine. -/
def RtCompletionAussage : Prop :=
  ∀ (state : RtState) tlas handler
    (next : RtState) (p g : Nat),
    evaluateTraceCompletion state tlas handler = some (next, .hitAccepted p g) →
      ∃ entry ∈ state.dispatch.submitted, entry.device = p ∧ p = tlas ∧
        entry.fence = g ∧ state.dispatch.fenceValue ≥ g ∧
        entry ∈ next.dispatch.completed

/-- Exhausting the declared budget takes the else channel and records no
    completion on the shared queue. -/
def RtBudgetAussage : Prop :=
  ∀ (state : RtState) tlas handler (next : RtState),
    state.dispatch.budget = 0 →
    state.dispatch.submitted.find? (fun entry => entry.device == tlas) ≠ none →
    state.dispatch.completionAnswer = false →
    evaluateTraceCompletion state tlas handler =
      some (next, .elseChannel handler) →
      next.dispatch.completed = state.dispatch.completed

/-- A pathtracer kernel with a bounce, an any-hit alphatest, instances with
    motion, and a build/refit sequence is admitted end to end: declaration,
    both BLAS builds, the TLAS build, the same-topology refit, two
    closest-hit bounces within the body-derived depth and the shared budget,
    the fence completion of the second trace, and a reorder of the hit
    lanes. -/
def RaytracePathtracerErfuellbarAussage : Prop :=
  ∃ (declGeoms : List RtGeomDecl) (missBody : List RtGuardedOp)
    (s0 s1 s2 s3 s4 s5 s6 done : RtState) (keys : List Nat),
    declAdmissible rtAmdFamily declGeoms missBody = true ∧
    evaluateBuildBlas s0 10 20 .triangle true false false false 99 =
      some (s1, .built 10) ∧
    evaluateBuildBlas s1 11 21 .sphere true false false false 99 =
      some (s2, .built 11) ∧
    evaluateBuildTlas s2 12 [(10, true, 1), (11, false, 1)] 99 =
      some (s3, .built 12) ∧
    evaluateRefit s3 10 20 99 = some (s4, .refitted 10) ∧
    evaluateTrace s4 12 0 true .accept 1 99 = some (s5, .hitAccepted 0) ∧
    evaluateTrace (releasePayload s5) 12 1 true .accept 1 99 =
      some (s6, .hitAccepted 0) ∧
    evaluateTraceCompletion
      { s6 with dispatch :=
        { s6.dispatch with fenceValue := 6, completionAnswer := true,
          budget := 1 } } 12 99 =
      some (done, .hitAccepted 6) ∧
    evaluateReorder keys [7, 8] 99 = some (rtReorderHits keys [7, 8], .reordered)

/-- A miss ends the traversal without writing, and `terminate` stops it:
    both with an unchanged payload claim. -/
def RtMissTerminateAussage : Prop :=
  (∀ state handler next outcome,
      bodyWritesPayload state.missBody = false →
      evaluateMiss state handler = some (next, outcome) →
        outcome = .missed ∧ next.writer = state.writer ∧
        next.stopped = state.stopped) ∧
  (∀ state geom body handler next outcome,
      claimPayloadAdmissible state body true = true →
      bounceBudgetOk state body true = true →
      state.stopped = false →
      executeHit state geom body true .ignore handler = some (next, outcome) →
        outcome = .hitIgnored ∧ next.stopped = false) ∧
  (∀ state geom body handler next outcome,
      bounceBudgetOk state body true = true →
      claimPayloadAdmissible state body true = true →
      executeHit state geom body true .terminate handler = some (next, outcome) →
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
    RtMemoryIsolationAussage ∧ RtCompletionAussage ∧ RtBudgetAussage ∧
    RtMissTerminateAussage ∧ RtNoHaltAussage

end Gabbro.Core.Ast.LowLevel.Raytracing
