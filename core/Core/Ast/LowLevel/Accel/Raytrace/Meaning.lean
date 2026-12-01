module

public import Core.Ast.LowLevel.Accel.Raytrace.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Raytracing

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.AccelDispatch

/-- One bounce stays within the derived depth and the shared budget: a
    closest-hit bounce takes its body-derived trace calls plus the bounce
    itself from the declaration-derived bound, and every hit takes its
    body-derived cost plus one from the dispatch budget. -/
def bounceBudgetOk (state : RtState) (body : List RtGuardedOp)
    (isClosest : Bool) : Bool :=
  (if isClosest then
    decide (state.depth + (bodyTraceCalls body + 1) ≤
      declDepthBound state.geoms)
   else true) &&
    decide (state.cost + (bodyCost body + 1) ≤ state.dispatch.budget)

theorem bounceBudgetOk_iff (state : RtState) (body : List RtGuardedOp)
    (isClosest : Bool) :
    bounceBudgetOk state body isClosest = true ↔
      (isClosest = true →
        state.depth + (bodyTraceCalls body + 1) ≤
          declDepthBound state.geoms) ∧
      state.cost + (bodyCost body + 1) ≤ state.dispatch.budget := by
  cases isClosest with
  | true =>
      simp only [bounceBudgetOk, if_true, Bool.and_eq_true,
        decide_eq_true_eq]
  | false =>
      simp only [bounceBudgetOk, if_false, Bool.true_and,
        decide_eq_true_eq, reduceCtorEq, false_implies, true_and]

/-- Payload linearity derived from the body: a writing closest-hit body
    needs a free claim; a non-writing closest-hit body needs nothing; an
    any-hit body is admitted only while it never writes. -/
def claimPayloadAdmissible (state : RtState) (body : List RtGuardedOp)
    (isClosest : Bool) : Bool :=
  match isClosest with
  | true => if bodyWritesPayload body then state.writer.isNone else true
  | false => !(bodyWritesPayload body)

theorem claimPayload_iff (state : RtState) (body : List RtGuardedOp)
    (isClosest : Bool) :
    claimPayloadAdmissible state body isClosest = true ↔
      (isClosest = true →
        bodyWritesPayload body = true → state.writer = none) ∧
      (isClosest = false → bodyWritesPayload body = false) := by
  cases isClosest with
  | true =>
      cases hwrites : bodyWritesPayload body with
      | true =>
          simp only [claimPayloadAdmissible, hwrites, if_true,
            Option.isNone_iff_eq_none]
          constructor
          · intro h
            exact ⟨fun _ _ => h, fun hcon => hcon.elim⟩
          · intro h
            exact h.1 True.intro rfl
      | false =>
          simp only [claimPayloadAdmissible, hwrites, if_false]
          constructor
          · intro _
            exact ⟨fun _ hcon => hcon.elim, fun hcon => hcon.elim⟩
          · intro _ _
            rfl
  | false =>
      simp only [claimPayloadAdmissible, reduceCtorEq, false_implies,
        true_and]

/-- The hit result of one program: ignore the hit, accept it, or terminate
    the traversal. -/
inductive RtHitResult where
  | ignore
  | accept
  | terminate
  deriving DecidableEq, Repr

/-- Observable outcomes. A missing slot, handle, layout byte or region takes
    the else channel; no operation halts. -/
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

/-- Execute one hit body: a refused payload claim or an exhausted bound
    takes the else channel with an unchanged frame. A writing body claims
    the linear payload; `terminate` stops the traversal. Cost and depth grow
    by the body-derived amounts. -/
def executeHit (state : RtState) (geom : Nat) (body : List RtGuardedOp)
    (isClosest : Bool) (result : RtHitResult) (handler : Nat) :
    Option (RtState × RtOutcome) :=
  if claimPayloadAdmissible state body isClosest = false then
    some (state, .elseChannel handler)
  else if bounceBudgetOk state body isClosest = false then
    some (state, .elseChannel handler)
  else match result with
    | .ignore => some ({ state with
        cost := state.cost + bodyCost body + 1,
        depth := state.depth +
          (if isClosest then bodyTraceCalls body + 1 else 0),
        writer := if bodyWritesPayload body then some geom else state.writer },
        .hitIgnored)
    | .accept => some ({ state with
        cost := state.cost + bodyCost body + 1,
        depth := state.depth +
          (if isClosest then bodyTraceCalls body + 1 else 0),
        writer := if bodyWritesPayload body then some geom else state.writer },
        .hitAccepted state.family)
    | .terminate => some ({ state with
        cost := state.cost + bodyCost body + 1,
        depth := state.depth +
          (if isClosest then bodyTraceCalls body + 1 else 0),
        writer := if bodyWritesPayload body then some geom else state.writer,
        stopped := true }, .hitTerminated)

/-- Release the linear payload at the end of a trace. -/
def releasePayload (state : RtState) : RtState :=
  { state with writer := none }

/-- A trace runs one hit body of its TLAS over the shared dispatch machine:
    the geometry selects the body, the hit updates depth, cost and the
    payload claim, and the dispatch queue records one packet whose fence the
    completion observes. -/
def evaluateTrace (state : RtState) (tlas geom : Nat) (isClosest : Bool)
    (result : RtHitResult) (mask handler : Nat) :
    Option (RtState × RtOutcome) :=
  if traceAdmissible state tlas = false then
    some (state, .elseChannel handler)
  else
    match state.geoms[geom]? with
    | none => some (state, .elseChannel handler)
    | some decl =>
        match (if isClosest then decl.closest else decl.anyHit) with
        | none => some (state, .elseChannel handler)
        | some body =>
            match executeHit state geom body isClosest result handler with
            | none => none
            | some (mid, outcome) =>
                match outcome.channel with
                | some _ => some (mid, outcome)
                | none =>
                    let adv := advanceDispatch mid
                    let entry : DispatchEntry :=
                      ⟨tlas, ⟨tlas, adv.dispatch.layout⟩,
                        ⟨tlas, adv.dispatch.layout⟩, adv.dispatch.pc⟩
                    some ({ adv with dispatch :=
                      { adv.dispatch with submitted :=
                          entry :: mid.dispatch.submitted } }, outcome)

/-- Completing a trace is the device answer of the dispatch machine: the
    fence must have reached the packet. A reached fence moves it to
    completed; an exhausted budget takes the else channel; otherwise the
    queue stays pending. This is the same fence rule as
    `AccelDispatch.evaluateCompletion`. -/
def evaluateTraceCompletion (state : RtState) (tlas handler : Nat) :
    Option (RtState × RtOutcome) :=
  match state.dispatch.submitted.find? (fun entry => entry.device == tlas) with
  | none => some (state, .elseChannel handler)
  | some entry =>
      if state.dispatch.completionAnswer = true ∧
          state.dispatch.fenceValue ≥ entry.fence then
        let disp := { (advanceDispatch state).dispatch with
          submitted :=
            state.dispatch.submitted.filter (fun e => e.device != tlas)
          completed := entry :: state.dispatch.completed }
        let next : RtState := { advanceDispatch state with dispatch := disp }
        some (next, .hitAccepted entry.fence)
      else if state.dispatch.budget = 0 then
        some (advanceDispatch state, .elseChannel handler)
      else
        some (state, .hitIgnored)

/-- A miss ends the traversal without writing: the miss body never holds
    the payload claim. -/
def evaluateMiss (state : RtState) (handler : Nat) :
    Option (RtState × RtOutcome) :=
  if bodyWritesPayload state.missBody then
    some (state, .elseChannel handler)
  else
    some (advanceDispatch state, .missed)

/-- Build one BLAS and record its kind and topology source. The micro-map
    flags are speed hints only: they change no meaning. -/
def evaluateBuildBlas (state : RtState) (target source : Nat)
    (kind : RtGeomKind)
    (compact allowRefit hasOpacity hasDisplacement : Bool)
    (handler : Nat) : Option (RtState × RtOutcome) :=
  if buildBlasAdmissible state target = false then
    some (state, .elseChannel handler)
  else
    some ({ advanceDispatch state with built := target :: state.built,
      blasKind := (target, kind) :: state.blasKind,
      blasSource := (target, source) :: state.blasSource }, .built target)

/-- Build one TLAS from built structures only, wiring instances with their
    motion flags and masks. -/
def evaluateBuildTlas (state : RtState) (tlas : Nat)
    (insts : List (Nat × Bool × Nat))
    (handler : Nat) : Option (RtState × RtOutcome) :=
  if buildTlasAdmissible state tlas insts = false then
    some (state, .elseChannel handler)
  else
    some ({ advanceDispatch state with built := tlas :: state.built,
      instances := insts.map (fun entry =>
        ⟨tlas, entry.1, entry.2.1, entry.2.2⟩) ++ state.instances },
      .built tlas)

/-- Refit a built structure from new vertices of the same topology. -/
def evaluateRefit (state : RtState) (target source : Nat)
    (handler : Nat) : Option (RtState × RtOutcome) :=
  if refitAdmissible state target source = false then
    some (state, .elseChannel handler)
  else
    some (advanceDispatch state, .refitted target)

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

/-- The typed shader-binding table the compiler generates from the
    declaration: one entry per bound body, never written by hand. -/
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
    Option (List RtGuardedOp) → List RtSbtEntry
  | some _ => [⟨geom, kind, geom, role⟩]
  | none => []

def sbtFromDeclAux : Nat → List RtGeomDecl → List RtSbtEntry
  | _, [] => []
  | idx, decl :: rest =>
      sbtRoleEntries idx decl.kind 0 decl.closest ++
      sbtRoleEntries idx decl.kind 1 decl.anyHit ++
      sbtRoleEntries idx decl.kind 2 decl.intersect ++
      sbtFromDeclAux (idx + 1) rest

def sbtFromDecl (geoms : List RtGeomDecl) : List RtSbtEntry :=
  sbtFromDeclAux 0 geoms

end Gabbro.Core.Ast.LowLevel.Raytracing
